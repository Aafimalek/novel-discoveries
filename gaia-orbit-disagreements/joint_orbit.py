"""Fit two physical Keplerians to HD 111232 astrometry and ground-based velocities."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from dataclasses import dataclass
import json
from pathlib import Path

from astropy import units as u
from astropy.constants import G, M_jup, M_sun, au
from astropy.time import Time
import numpy as np
from scipy.optimize import brentq, least_squares

from fit_gaia import ROOT, by_visit, read_data

REFERENCE = 2457936.875
PARALLAX = 34.45
HOST_MASS = .90
RV_FLOOR = {"CORALIE": 5., "MIKE": 4., "HARPS-pre": 3.0, "HARPS-post": 3.0}
LOWER = np.array([np.log(1080.), .05, -4*np.pi, -4*np.pi, -.97, -4*np.pi,
                  np.log(6000.), .001, -4*np.pi, -4*np.pi, -.97, -4*np.pi])
UPPER = np.array([np.log(1250.), .42, 4*np.pi, 4*np.pi, .97, 4*np.pi,
                  np.log(150000.), .965, 4*np.pi, 4*np.pi, .97, 4*np.pi])
JAU = au.value


@dataclass
class RadialVelocity:
    time: np.ndarray
    group: np.ndarray
    value: np.ndarray
    error: np.ndarray

    def select(self, keep):
        return RadialVelocity(self.time[keep], self.group[keep], self.value[keep], self.error[keep])


def read_rv(path):
    with path.open(newline="", encoding="ascii") as stream:
        columns = list(csv.DictReader(stream))
    values = np.array([[float(row[key]) for key in ("bjd", "velocity_m_s", "formal_error_m_s")]
                       for row in columns])
    return RadialVelocity(values[:, 0], np.array([row["instrument"] for row in columns]),
                          values[:, 1], values[:, 2])


def eccentric_anomaly(mean, ecc):
    mean = (mean+np.pi)%(2*np.pi)-np.pi
    estimate = mean+np.sign(mean)*.85*ecc
    for _ in range(32):
        residual = estimate-ecc*np.sin(estimate)-mean
        derivative = 1-ecc*np.cos(estimate)
        step = residual/(derivative-.5*residual*ecc*np.sin(estimate)/derivative)
        estimate -= step
        if np.max(abs(step)) < 2e-13:
            return estimate
    raise ValueError("Kepler equation failed to converge")


def projected_orbit(params, time, astrom, parallax=PARALLAX):
    log_p, ecc, omega, mean_reference, cos_inc, node = params
    period = np.exp(log_p)
    e = eccentric_anomaly(mean_reference+2*np.pi*(time-REFERENCE)/period, ecc)
    xi = np.cos(e)-ecc
    eta = np.sqrt(1-ecc**2)*np.sin(e)
    cw, sw = np.cos(omega), np.sin(omega)
    if astrom is None:
        # Derivative of the line-of-sight displacement, in m/s per unit K.
        return (-sw*np.sin(e)+cw*np.sqrt(1-ecc**2)*np.cos(e))*np.sqrt(1-ecc**2)/(1-ecc*np.cos(e))
    parallel = cw*xi-sw*eta
    cross = cos_inc*(sw*xi+cw*eta)
    co, so = np.cos(node), np.sin(node)
    east, north = so*parallel+co*cross, co*parallel-so*cross
    axis_mas = parallax*period*86400*np.sqrt(1-ecc**2)/(2*np.pi*JAU*np.sqrt(1-cos_inc**2))
    return axis_mas*(east*astrom[:, 0]+north*astrom[:, 1])


class JointFit:
    def __init__(self, velocities, gaia, astrom_floor=.025, rv_floor_scale=1., parallax=PARALLAX):
        self.rv, self.gaia, self.parallax = velocities, gaia, parallax
        self.names = np.unique(velocities.group)
        self.rv_error = np.hypot(velocities.error,
                                 rv_floor_scale*np.array([RV_FLOOR[key] for key in velocities.group]))
        self.rv_basis = (velocities.group[:, None] == self.names).astype(float)
        self.drift = secular_drift(velocities.time)
        self.rv_projection = np.linalg.qr(self.rv_basis/self.rv_error[:, None])[0]
        y_rv = (velocities.value-self.drift)/self.rv_error
        self.y_rv = y_rv-self.rv_projection@(self.rv_projection.T@y_rv)
        if gaia is not None:
            self.gaia_error = np.hypot(gaia.error, astrom_floor)
            self.motion = gaia.design[:, :6].copy()
            # The source's measured radial motion adds a perspective term to proper motion.
            perspective_factor = -radial_pc_per_year()*(parallax/1000.)
            self.motion[:, 3:5] += 2*perspective_factor*gaia.design[:, 6:8]
            self.astrom_projection = np.linalg.qr(self.motion/self.gaia_error[:, None])[0]
            y_astrom = gaia.value/self.gaia_error
            self.y_astrom = y_astrom-self.astrom_projection@(self.astrom_projection.T@y_astrom)
        else:
            self.y_astrom = np.empty(0)

    def system(self, params):
        orbits = params.reshape(-1, 6)
        r = np.column_stack([projected_orbit(planet, self.rv.time, None) for planet in orbits])
        rw = r/self.rv_error[:, None]
        rw -= self.rv_projection@(self.rv_projection.T@rw)
        if self.gaia is None:
            return r, None, rw, self.y_rv
        a = np.column_stack([projected_orbit(planet, self.gaia.time, self.gaia.design, self.parallax)
                             for planet in orbits])
        aw = a/self.gaia_error[:, None]
        aw -= self.astrom_projection@(self.astrom_projection.T@aw)
        return r, a, np.vstack((rw, aw)), np.r_[self.y_rv, self.y_astrom]

    def residual(self, params):
        _, _, x, y = self.system(params)
        coefficients = np.linalg.lstsq(x, y, rcond=None)[0]
        return y-x@coefficients

    def solution(self, vector):
        r, a, x, y = self.system(vector)
        ks = np.linalg.lstsq(x, y, rcond=None)[0]
        gamma = np.linalg.lstsq(self.rv_basis/self.rv_error[:, None],
                                (self.rv.value-r@ks-self.drift)/self.rv_error, rcond=None)[0]
        v_residual = self.rv.value-self.rv_basis@gamma-r@ks-self.drift
        out = {"chi2": float(np.sum(self.residual(vector)**2)),
               "rv_chi2": float(np.sum((v_residual/self.rv_error)**2)),
               "rv_rms_m_s": float(np.sqrt(np.mean(v_residual**2))),
               "rv_offsets_m_s": dict(zip(self.names.tolist(), gamma.tolist(), strict=True)),
               "parameter_vector": vector.tolist(), "signed_amplitude_m_s": ks.tolist(),
               "components": [orbital_elements(p, k, self.gaia is not None) for p, k in
                              zip(vector.reshape(-1, 6), ks, strict=True)]}
        if a is not None:
            beta = np.linalg.lstsq(self.motion/self.gaia_error[:, None],
                                   (self.gaia.value-a@ks)/self.gaia_error, rcond=None)[0]
            residual = self.gaia.value-self.motion@beta-a@ks
            out.update({"gaia_chi2": float(np.sum((residual/self.gaia_error)**2)),
                        "gaia_rms_mas": float(np.sqrt(np.mean(residual**2))),
                        "gaia_nuisance_fit": beta.tolist()})
        return out


def radial_pc_per_year():
    return (104.55*u.km/u.s).to_value(u.pc/u.yr)


def secular_drift(time):
    distance = 1000/PARALLAX
    transverse_kms = 4.74047*.1159*distance
    mps_year = ((transverse_kms*u.km/u.s)**2/(distance*u.pc)).to_value(u.m/u.s/u.yr)
    return mps_year*(time-REFERENCE)/365.25


def orbital_elements(parameters, signed_k, has_astrometry):
    log_period, ecc, omega, phase, cos_i, node = parameters
    period, k = np.exp(log_period), abs(signed_k)
    if signed_k < 0:
        omega += np.pi
    output = {
        "period_years": float(period/365.25), "eccentricity": ecc,
        "stellar_periastron_deg": float(np.rad2deg(omega)%360),
        "next_periastron_bjd_from_reference": float(REFERENCE+period*((-phase/(2*np.pi))%1)),
        "k_m_s": k,
    }
    if has_astrometry:
        sini = np.sqrt(1-cos_i**2)
        mass_function = k**3*period*86400*(1-ecc**2)**1.5/(2*np.pi*G.value*M_sun.value)
        mass = brentq(lambda m: (m*sini)**3/(HOST_MASS+m)**2-mass_function, 0, 5)
        a_rel = (G.value*(HOST_MASS+mass)*M_sun.value*(period*86400/(2*np.pi))**2)**(1/3)/JAU
        output.update({"inclination_deg": float(np.rad2deg(np.arccos(cos_i))),
                       "ascending_node_deg": float(np.rad2deg(node)%360),
                       "companion_mass_mjup": float(mass*M_sun.value/M_jup.value),
                       "relative_semimajor_axis_au": a_rel})
    return output


def start(period, ecc, omega, tp, inc, node):
    phase = (2*np.pi*(REFERENCE-tp)/period+np.pi)%(2*np.pi)-np.pi
    return np.array([np.log(period), ecc, np.deg2rad((omega+180)%360-180),
                     phase, np.cos(np.deg2rad(inc)), np.deg2rad((node+180)%360-180)])


IN = start(1169., .214, 94., 2452361., 106., 43.)
FENG = start(26472., .558, 34., 2432870., 88., 64.)
XIAO = start(32100., .326, 324., 2459478., 77., 64.)


def minimize_fit(fit, vector, period_days=None, n=680):
    size = len(vector)
    select = np.ones(size, dtype=bool)
    if fit.gaia is None:
        select[4::6] = select[5::6] = False
    if period_days is not None:
        vector = vector.copy()
        vector[6] = np.log(period_days)
        select[6] = False
    lo, hi = LOWER[:size][select], UPPER[:size][select]

    def full(params):
        hypothesis = vector.copy()
        hypothesis[select] = params
        return hypothesis

    optimization = least_squares(lambda x: fit.residual(full(x)),
                                 np.clip(vector[select], lo+1e-8, hi-1e-8), bounds=(lo, hi),
                                 x_scale="jac", ftol=2e-9, xtol=2e-9, gtol=2e-8, max_nfev=n)
    return full(optimization.x), float(2*optimization.cost)


def initial_solutions(fit, n=680):
    vectors = [np.r_[IN, c] for c in (FENG, XIAO)]
    for year in (25., 40., 65., 100., 170., 280.):
        for ecc, phase, omega in ((.18, -.25, -22.), (.53, -.35, 22.), (.72, .4, 55.), (.60, -.05, 5.)):
            c = start(year*365.25, ecc, omega, REFERENCE-phase*year*365.25, 105., 65.)
            vectors.append(np.r_[IN, c])
    with ThreadPoolExecutor(max_workers=4) as pool:
        opts = list(pool.map(lambda v: minimize_fit(fit, v, n=n), vectors))
    return sorted(opts, key=lambda x: x[1])


def predictions(rv, solution):
    vectors = np.array(solution["parameter_vector"]).reshape(-1, 6)
    orbital = sum(k*projected_orbit(p, rv.time, None) for k, p in
                  zip(solution["signed_amplitude_m_s"], vectors, strict=True))
    return orbital+secular_drift(rv.time)


def error_groups(rv, solution):
    pred = predictions(rv, solution)
    rows = {}
    for key in np.unique(rv.group):
        use = rv.group == key
        residual = rv.value[use]-pred[use]
        offset = solution["rv_offsets_m_s"].get(key)
        # An entirely new instrument has an unknown additive offset.
        if offset is None:
            offset = float(residual.mean())
        rows[key] = {"count": int(use.sum()), "rms_m_s": float(np.sqrt(np.mean((residual-offset)**2))),
                     "largest_absolute_error_m_s": float(np.max(abs(residual-offset)))}
    return rows


def period_profile(fit, starting, grid):
    def one(period):
        candidates = [minimize_fit(fit, vector, period_days=period*365.25, n=240)
                      for vector in starting]
        optimum, _ = min(candidates, key=lambda row: row[1])
        return fit.solution(optimum)

    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(one, grid))


def primary_rows(rv):
    # All reported MIKE epochs precede the spectrograph's commissioning.
    return rv.group != "MIKE"


def run(inputs):
    rv = read_rv(inputs/"joint-rv"/"rv-eso.csv")
    alternate = read_rv(inputs/"joint-rv"/"rv-serval.csv")
    gaia = by_visit(read_data(inputs/"hd111232.csv"))
    base = rv.select(primary_rows(rv))
    fit = JointFit(base, gaia)
    choices = initial_solutions(fit, n=340)
    best = fit.solution(choices[0][0])
    print("Joint fit", best, flush=True)
    grid = np.unique(np.r_[np.geomspace(17., 409., 30), 26472.44623/365.25, 32100./365.25,
                           np.arange(31., 61., 2.), best["components"][1]["period_years"]])
    starting = [choices[0][0], np.r_[IN, FENG], np.r_[IN, XIAO]]
    profile = period_profile(fit, starting, grid)
    print("Period profile", [(round(r["components"][1]["period_years"], 2),
                              round(r["chi2"]-best["chi2"], 2)) for r in profile], flush=True)
    if min(r["chi2"] for r in profile) < best["chi2"]-1e-4:
        champion = min(profile, key=lambda r: r["chi2"])
        vector, _ = minimize_fit(fit, np.asarray(champion["parameter_vector"]))
        best = fit.solution(vector)
        starting[0] = vector
    scenarios = {
        "serval_hybrid": JointFit(alternate.select(primary_rows(alternate)), gaia),
        "larger_floors": JointFit(base, gaia, astrom_floor=.05, rv_floor_scale=1.5),
        "harps_only": JointFit(rv.select(np.char.startswith(rv.group, "HARPS")), gaia),
        "rv_only": JointFit(base, None),
    }
    sensitivity = {}
    for key, scenario in scenarios.items():
        v, _ = min((minimize_fit(scenario, seed, n=380) for seed in starting), key=lambda r: r[1])
        sensitivity[key] = scenario.solution(v)
        print(key, sensitivity[key]["components"][1], flush=True)
    heldout = base.time >= Time("2019-01-01", scale="utc").tdb.jd
    train = JointFit(base.select(~heldout), gaia)
    train_candidates = initial_solutions(train, n=340)
    holdout_rows = base.select(heldout)
    train_results = {}
    for key, period in [("free", None), ("feng_period", 26472.44623), ("xiao_period", 32100.)]:
        # No use of the withheld nights in selecting starts or train parameters.
        trials = train_candidates[:8] if period is None else [
            minimize_fit(train, pair[0], period_days=period) for pair in train_candidates[:8]]
        vector, _ = min(trials, key=lambda r: r[1])
        sol = train.solution(vector)
        train_results[key] = {"training": sol, "withheld": error_groups(holdout_rows, sol)}
    holdout = error_groups(rv.select(~primary_rows(rv)), best)
    return {
        "joint": best, "profile": profile, "sensitivities": sensitivity,
        "training_through_2018": train_results, "rejected_rv_scores": holdout,
        "counts": {"main_rv_nights": len(base.time), "gaia_visits": len(gaia.time),
                   "post_2018_test_nights": int(heldout.sum())},
        "assumed_host_mass_solar": HOST_MASS, "reference_parallax_mas": PARALLAX,
        "main_noise_rv_floor_m_s": RV_FLOOR, "main_noise_gaia_floor_mas": .025,
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    json_result = json.dumps(run(args.inputs), sort_keys=True, indent=2)+"\n"
    args.output.write_text(json_result, encoding="utf-8", newline="\n")
