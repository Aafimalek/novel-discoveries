"""Predict held-out Gaia observations and measure orbital curvature."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from astropy import units as u
from astropy.constants import au
from astropy.time import Time, TimeDelta
from scipy.linalg import solve_triangular
from scipy.optimize import differential_evolution, minimize_scalar

ROOT = Path(__file__).resolve().parent
TCB_ZERO = Time("2010-01-01T00:00:00", scale="tcb")
REFERENCE_YEAR = 2017.5
DATE_CENTER = 2458000.
DR3_END = Time("2017-05-28T23:59:59", scale="utc").tdb.jd
NOISE_FLOORS = (.015, .025, .05)
TRIALS = 8192
SEED = 20261203


@dataclass
class Observations:
    time: np.ndarray
    visit: np.ndarray
    design: np.ndarray
    value: np.ndarray
    error: np.ndarray
    slot: np.ndarray | None = None

    def select(self, keep):
        slot = self.slot[keep] if self.slot is not None else None
        return Observations(self.time[keep], self.visit[keep], self.design[keep],
                            self.value[keep], self.error[keep], slot)


def read_data(path):
    rows = np.genfromtxt(path, names=True, delimiter=",", dtype=None, encoding="ascii")
    time = TCB_ZERO+TimeDelta((rows["tcb_ns"]+rows["barycentric_correction_ns"])*1e-9, format="sec", scale="tcb")
    dt = time.tcb.jyear - REFERENCE_YEAR
    angle = np.deg2rad(rows["scan_angle_deg"])
    east, north = np.sin(angle), np.cos(angle)
    design = np.column_stack((east, north, rows["parallax_factor_al"], east*dt, north*dt,
                              rows["colour_factor_al"], .5*east*dt**2, .5*north*dt**2))
    return Observations(time.tdb.jd, rows["transit_id"], design, rows["position_mas"],
                        rows["error_mas"], rows["ccd_index"])


def by_visit(obs):
    rows = []
    weights = 1/obs.error**2
    for visit in np.unique(obs.visit):
        indices = obs.visit == visit
        w = weights[indices]
        values = np.column_stack((obs.time[indices], obs.design[indices], obs.value[indices]))
        rows.append([*np.average(values, axis=0, weights=w), np.sqrt(1/w.sum())])
    data = np.array(rows)
    order = np.argsort(data[:, 0])
    return Observations(data[order, 0], np.unique(obs.visit)[order],
                        data[order, 1:-2], data[order, -2], data[order, -1])


def kepler_basis(time, design, period, ecc, periastron):
    mean = (2*np.pi*(time-periastron)/period+np.pi)%(2*np.pi)-np.pi
    anomaly = mean.copy()
    for _ in range(32):
        move = (anomaly-ecc*np.sin(anomaly)-mean)/(1-ecc*np.cos(anomaly))
        anomaly -= move
        if abs(move).max() < 1e-12:
            break
    else:
        raise ValueError("Kepler solver did not converge")
    east, north = design[:, :2].T
    x, y = np.cos(anomaly)-ecc, np.sqrt(1-ecc**2)*np.sin(anomaly)
    return np.column_stack((north*x, east*x, north*y, east*y))


def weighted_solve(design, observed, error):
    x, y = design/error[:, None], observed/error
    beta, _, rank, _ = np.linalg.lstsq(x, y, rcond=None)
    if rank != design.shape[1]:
        raise ValueError("The orbit fit is rank deficient")
    return beta


def score(resid, error):
    return {"visits": len(resid), "rms_mas": float(np.sqrt(np.mean(resid**2))),
            "chi2": float(np.sum((resid/error)**2))}


def describe_orientation(coeff):
    a, b, f, g = coeff
    major, minor = np.linalg.svd([[a, f], [b, g]], compute_uv=False)
    inc = np.rad2deg(np.arccos(np.clip(np.sign(a*g-b*f)*minor/major, -1, 1)))
    return {"semimajor_axis_mas": float(major), "inclination_deg": float(inc)}


def orbit_design(obs, period, ecc, tp, acceleration=False):
    base = obs.design if acceleration else obs.design[:, :6]
    orbit = kepler_basis(obs.time, obs.design, period, ecc, tp)
    return np.column_stack((base, orbit))


def orbit_summary(design, obs, floor, acceleration=False):
    error = np.hypot(obs.error, floor)
    beta = weighted_solve(design, obs.value, error)
    summary = score(obs.value-design@beta, error)
    summary["coefficients"] = beta.tolist()
    summary["orientation"] = describe_orientation(beta[-4:])
    if acceleration:
        summary["acceleration_mas_yr2_east_north"] = beta[6:8].tolist()
    return summary


def optimize_orbit(obs, floor, acceleration, bounds, seed):
    error = np.hypot(obs.error, floor)
    base = obs.design if acceleration else obs.design[:, :6]
    q = np.linalg.qr(base/error[:, None])[0]
    y = obs.value/error
    residual = y-q@(q.T@y)

    def cost(params):
        period, ecc, phase = params
        orbit = kepler_basis(obs.time, obs.design, period, ecc, DATE_CENTER+period*phase)/error[:, None]
        orbit -= q@(q.T@orbit)
        beta = np.linalg.lstsq(orbit, residual, rcond=None)[0]
        r = residual-orbit@beta
        return r@r

    phase_centered = [(bounds[0], bounds[1]), (.005, .85), (-1., 1.)]
    fit = differential_evolution(cost, phase_centered, seed=seed, popsize=14, maxiter=300, tol=1e-9)
    if not fit.success:
        raise ValueError("Period search did not converge")
    period, ecc, phase = fit.x
    tp = DATE_CENTER+period*(phase % 1)
    design = orbit_design(obs, period, ecc, tp, acceleration)
    result = orbit_summary(design, obs, floor, acceleration)
    return {**result, "period_days": float(period), "eccentricity": float(ecc), "periastron_bjd": float(tp)}


def best_training_phase(obs, training, period, ecc, error):
    def cost(phase):
        model = orbit_design(obs, period, ecc, DATE_CENTER+period*(phase % 1))
        m = model[training]
        b = weighted_solve(m, obs.value[training], error[training])
        r = (obs.value[training]-m@b)/error[training]
        return r@r

    phase_grid = np.arange(96)/96
    values = [cost(p) for p in phase_grid]
    minima = [p for i, p in enumerate(phase_grid) if values[i] <= min(values[i-1], values[(i+1)%96])]
    best = min((minimize_scalar(cost, bounds=(p-1/96, p+1/96), method="bounded",
                                options={"xatol": 1e-10}) for p in minima), key=lambda x: x.fun)
    return DATE_CENTER+period*(best.x % 1)


def predict_comparison(obs, specs, floor):
    training = obs.time <= DR3_END
    error = np.hypot(obs.error, floor)
    rows = {}
    # Both orbit hypotheses receive the same coefficients and free phase on the early data.
    for name, spec in specs.items():
        p, e = spec["period_days"], spec["eccentricity"]
        tp = best_training_phase(obs, training, p, e, error)
        design = orbit_design(obs, p, e, tp)
        beta = weighted_solve(design[training], obs.value[training], error[training])
        r = obs.value-design@beta
        rows[name] = {"phase_epoch_bjd": tp, "training": score(r[training], error[training]),
                      "held_out": score(r[~training], error[~training]), "residual_mas": r.tolist()}
    return rows


def curvature_test(obs, spec, floor):
    period, ecc, tp = (spec[key] for key in ("period_days", "eccentricity", "periastron_bjd"))
    base = orbit_design(obs, period, ecc, tp)
    full = orbit_design(obs, period, ecc, tp, True)
    error = np.hypot(obs.error, floor)
    all_models = {
        "single_star": obs.design[:, :6], "curvature_only": obs.design,
        "orbit_only": base, "orbit_and_curvature": full,
    }
    full_fits, split_tests = {}, {}
    for name, model in all_models.items():
        beta = weighted_solve(model, obs.value, error)
        full_fits[name] = {**score(obs.value-model@beta, error), "parameters": len(beta), "coefficients": beta.tolist()}
    n = len(obs.time)
    tests = {
        "chronological_last_quarter": [np.arange(n) >= int(.75*n)],
        "alternating_visits": [(np.arange(n)%2 == 0), (np.arange(n)%2 == 1)],
        "interleaved_30d_blocks": [((obs.time-obs.time.min())//30 % 2 == i) for i in (0, 1)],
    }
    for test_name, masks in tests.items():
        rows = []
        for test in masks:
            row = {}
            for name, model in all_models.items():
                beta = weighted_solve(model[~test], obs.value[~test], error[~test])
                row[name] = score(obs.value[test]-model[test]@beta, error[test])
                if name == "orbit_and_curvature":
                    row["fitted_acceleration_mas_yr2_east_north"] = beta[6:8].tolist()
            rows.append(row)
        split_tests[test_name] = rows

    zero_w = base/error[:, None]
    q = np.linalg.qr(zero_w)[0]
    extra = obs.design[:, 6:8]/error[:, None]
    q2 = np.linalg.qr(extra-q@(q.T@extra))[0]
    y = obs.value/error
    observed = np.sum((q2.T@y)**2)
    null_residual = y-q@(q.T@y)
    xw = full/error[:, None]
    influence = np.linalg.pinv(xw)[6:8]
    best = np.array(full_fits["orbit_and_curvature"]["coefficients"])
    full_residual = y-xw@best
    rand = np.random.default_rng(SEED)
    bootstrap = {}
    for days in (30, 60):
        _, block = np.unique(np.floor((obs.time-obs.time.min())/days), return_inverse=True)
        signs = 2*rand.integers(0, 2, size=(TRIALS, block.max()+1))-1
        signs = signs[:, block]
        null = np.sum(((signs*null_residual)@q2)**2, axis=1)
        bootstrap[days] = {
            "block_count": int(block.max()+1),
            "delta_chi2": float(observed),
            "tail": (1+int(np.count_nonzero(null >= observed)))/(TRIALS+1),
            "acceleration_marginal_95_percentile": np.quantile(
                best[6:8]+(signs*full_residual)@influence.T, [.025, .975], axis=0).tolist(),
        }
    return {"models": full_fits, "holdouts": split_tests, "wild_sign_test": bootstrap}


def ccd_sensitivity(obs, spec, floor):
    p, e, tp = (spec[key] for key in ("period_days", "eccentricity", "periastron_bjd"))
    result = {}
    for accelerated in (False, True):
        model = orbit_design(obs, p, e, tp, accelerated)
        xw = np.empty_like(model)
        yw = np.empty_like(obs.value)
        for visit in np.unique(obs.visit):
            mask = obs.visit == visit
            covariance = np.diag(obs.error[mask]**2)+floor**2
            lower = np.linalg.cholesky(covariance)
            xw[mask] = solve_triangular(lower, model[mask], lower=True)
            yw[mask] = solve_triangular(lower, obs.value[mask], lower=True)
        beta = np.linalg.lstsq(xw, yw, rcond=None)[0]
        r = yw-xw@beta
        result["orbit_and_curvature" if accelerated else "orbit_only"] = {
            "chi2": float(r@r), "coefficients": beta.tolist(),
            "rms_mas": float(np.sqrt(np.mean((obs.value-model@beta)**2))),
        }
    return result


def outer_test(obs, spec, floor):
    """Evaluate the published median outer orbit with and without sky orientation refitting."""
    outer = json.loads((ROOT/"outer-companion.json").read_bytes())
    period, ecc, tp = (spec[key] for key in ("period_days", "eccentricity", "periastron_bjd"))
    inner = orbit_design(obs, period, ecc, tp)
    error = np.hypot(obs.error, floor)
    prior_period, prior_ecc, prior_tp = (outer[k] for k in ("period_days", "eccentricity", "periastron_bjd"))
    inc, omega, node = np.deg2rad([outer[k] for k in ("inclination_deg", "stellar_periastron_deg",
                                                      "ascending_node_deg")])
    alpha = (outer["parallax_mas"]*outer["rv_amplitude_m_s"]*prior_period*86400
             *np.sqrt(1-prior_ecc**2)/(2*np.pi*au.value*np.sin(inc)))
    basis = kepler_basis(obs.time, obs.design, prior_period, prior_ecc, prior_tp)
    # First rotate by the argument of periastron, then rotate the sky axes by the node.
    clockwise = np.array([np.cos(omega), np.sin(omega)*np.cos(inc),
                          -np.sin(omega), np.cos(omega)*np.cos(inc)])
    quarter_turn = np.array([-clockwise[1], clockwise[0], -clockwise[3], clockwise[2]])
    sky = alpha*(basis@np.column_stack((clockwise, quarter_turn)))
    nominal = sky@np.array([np.cos(node), np.sin(node)])
    reference = Time(REFERENCE_YEAR, format="jyear", scale="tcb").tdb.jd
    angles = kepler_basis(np.array([reference]), np.ones((1, 2)), prior_period, prior_ecc, prior_tp)
    x, y = angles[0, 0], angles[0, 2]
    r = 1-prior_ecc*(x+prior_ecc)
    a, b, f, g = alpha*(clockwise*np.cos(node)+quarter_turn*np.sin(node))
    predicted_acceleration = -(2*np.pi*365.25/prior_period)**2/r**3*np.array([b*x+g*y, a*x+f*y])

    results = {}
    for label, imposed, design in (
        ("no_outer", 0., inner),
        ("published_median_outer", nominal, inner),
        ("opposite_node", -nominal, inner),
        ("free_orientation_and_scale", 0., np.column_stack((inner, sky))),
        ("constant_acceleration", 0., orbit_design(obs, period, ecc, tp, True)),
    ):
        y = obs.value-imposed
        beta = weighted_solve(design, y, error)
        residual = y-design@beta
        results[label] = score(residual, error)
        if label == "free_orientation_and_scale":
            scale = float(np.hypot(*beta[-2:]))
            node_deg = float(np.rad2deg(np.arctan2(beta[-1], beta[-2]))%360)
            _, blocks = np.unique(np.floor((obs.time-obs.time.min())/30), return_inverse=True)
            rng = np.random.default_rng(SEED)
            signs = 2*rng.integers(0, 2, size=(TRIALS, blocks.max()+1))-1
            response = np.linalg.pinv(design/error[:, None])[-2:]
            estimates = beta[-2:]+(signs[:, blocks]*(residual/error))@response.T
            angle = np.rad2deg(np.arctan2(estimates[:, 1], estimates[:, 0]))
            angle_unwrapped = node_deg+(angle-node_deg+180)%360-180
            results[label].update({
                "scale": scale, "node_deg": node_deg,
                "node_bootstrap_95_deg_conditional": np.quantile(angle_unwrapped, [.025, .975]).tolist(),
                "scale_bootstrap_95_conditional": np.quantile(
                    np.hypot(estimates[:, 0], estimates[:, 1]), [.025, .975]).tolist(),
            })
        if label == "constant_acceleration":
            # Change in angular proper motion caused by the known systemic radial velocity.
            radial_pc_yr = (outer["systemic_rv_km_s"]*u.km/u.s).to_value(u.pc/u.yr)
            perspective = -2*radial_pc_yr*(beta[2]/1000)*beta[3:5]
            results[label]["perspective_mas_yr2_east_north"] = perspective.tolist()
    return {"nominal_acceleration_mas_yr2_east_north": predicted_acceleration.tolist(),
            "nominal_semimajor_axis_mas": float(alpha), "fits": results}


def nss_holdout(raw, accepted, spec, floor):
    used_by_nss = np.array([slot in accepted.get(str(visit), ())
                            for visit, slot in zip(raw.visit, raw.slot, strict=True)])
    absent_from_nss = np.array([str(visit) not in accepted for visit in raw.visit])
    training, test = by_visit(raw.select(used_by_nss)), by_visit(raw.select(absent_from_nss))
    p, e, tp = (spec[key] for key in ("period_days", "eccentricity", "periastron_bjd"))
    w_train, w_test = (np.hypot(obs.error, floor) for obs in (training, test))
    out = {"nss_mask_ccds": sum(len(slots) for slots in accepted.values()),
           "agis_and_nss_training_ccds": int(used_by_nss.sum()),
           "held_out_ccds": int(absent_from_nss.sum()), "held_out_bjd": test.time.tolist()}
    for name, add_acceleration in (("orbit_only", False), ("orbit_and_curvature", True)):
        train_design, test_design = (orbit_design(obs, p, e, tp, add_acceleration) for obs in (training, test))
        beta = weighted_solve(train_design, training.value, w_train)
        test_residual = test.value-test_design@beta
        out[name] = {"training": score(training.value-train_design@beta, w_train),
                     "held_out": score(test_residual, w_test), "held_out_residual_mas": test_residual.tolist()}
    return out


def analyze(data_dir):
    definitions = json.loads((ROOT/"ephemerides.json").read_bytes())
    provenance = json.loads((data_dir/"sources.json").read_bytes())
    masks = json.loads((data_dir/"nss-masks.json").read_bytes())
    stars = {}
    for star, specs in definitions.items():
        path = data_dir/f"{star}.csv"
        if sha256(path.read_bytes()).hexdigest() != provenance[star]["fit_csv_sha256"]:
            raise ValueError(f"Gaia input hash mismatch: {star}")
        raw = read_data(path)
        visits = by_visit(raw)
        stars[star] = {
            "source_id": provenance[star]["source_id"], "ccd_count": len(raw.time),
            "visit_count": len(visits.time), "t_bjd_range": [float(raw.time.min()), float(raw.time.max())],
            "visit_bjd": visits.time.tolist(),
            "early_predict": {str(f): predict_comparison(visits, specs, f) for f in NOISE_FLOORS},
            "ccd_fit_0.025": ccd_sensitivity(raw, specs["doppler"], .025),
        }
        if star == "hd111232":
            stars[star]["curvature"] = {str(f): curvature_test(visits, specs["doppler"], f) for f in NOISE_FLOORS}
            stars[star]["alternate_ephemeris"] = curvature_test(visits, specs["alternate"], .025)
            stars[star]["outer_forecast"] = outer_test(visits, specs["doppler"], .025)
            stars[star]["nss_mask_holdout"] = {
                str(f): nss_holdout(raw, masks[star]["accepted_visits"], specs["doppler"], f)
                for f in NOISE_FLOORS
            }
            bounds = (700., 1650.)
        else:
            bounds = (700., 1750.)
        stars[star]["free_orbits"] = {
            str(acceleration): optimize_orbit(visits, .025, acceleration, bounds, SEED)
            for acceleration in (False, True)
        }
        print(star, stars[star]["ccd_count"], stars[star]["visit_count"], flush=True)
    return {"early_cut_bjd_tdb": DR3_END, "bootstrap_trials": TRIALS, "bootstrap_seed": SEED,
            "nuisance_reference_epoch_tcb": REFERENCE_YEAR, "stars": stars}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_directory", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    result = analyze(args.data_directory)
    args.results.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8", newline="\n")
