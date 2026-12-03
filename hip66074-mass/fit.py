"""Jointly fit public epoch astrometry and spectroscopy of HIP 66074."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import json

from astropy.constants import G, M_jup, M_sun, au
from astropy.io import fits
from astropy.time import Time, TimeDelta
import numpy as np
from scipy.linalg import solve_triangular
from scipy.optimize import least_squares

ROOT = Path(__file__).resolve().parent
SOURCE = 1712614124767394816
PERI_CENTER = Time(2459962.48, format="jd", scale="utc").tdb.jd
PARALLAX = 28.1847
MASS_STAR = .705
FLOORS = (.03, .05, .08)
MASSES = [.75, 1., 1.5, 2., 2.5, 2.75, 3., 3.25, 3.5, 4., 4.5, 5., 6., 7.]
LOW = [200., .85, -3.2, -2.5, .2, -.99999, -8.]
HIGH = [500., .985, -2.0, 2.5, 15., .99999, 8.]

@dataclass
class Series:
    t: np.ndarray
    design: np.ndarray
    value: np.ndarray
    cov: np.ndarray

    def subset(self, keep):
        return Series(self.t[keep], self.design[keep], self.value[keep], self.cov[np.ix_(keep, keep)])


def astrometry(path, floor):
    visits = []
    with fits.open(path, checksum=True) as archive:
        data = archive[1].data
        if set(data["source_id"]) != {SOURCE}:
            raise ValueError("Wrong Gaia source")
        for row in data:
            keep = row["used_by_agis_al"].astype(bool)
            if not keep.any():
                continue
            t = Time("2010-01-01", scale="tcb") + TimeDelta(
                (row["obs_time_tcb"][keep] + row["obs_time_bary_corr"])*1e-9, format="sec")
            dt = t.tcb.jyear - 2017.5
            angle = np.deg2rad(row["scan_pos_angle"][keep])
            s, c = np.sin(angle), np.cos(angle)
            sigma = row["centroid_pos_error_al"][keep]
            d = np.column_stack((s, c, np.full(len(t), row["parallax_factor_al"]), s*dt, c*dt,
                                 row["colour_factor_al"][keep], row["centroid_pos_al"][keep]))
            w = 1/sigma**2
            visits.append(np.r_[np.average(t.tdb.jd, weights=w), np.average(d, weights=w, axis=0),
                                1/w.sum(), keep.sum()])
    rows = np.array(sorted(visits, key=lambda row: row[0]))
    return Series(rows[:, 0], rows[:, 1:7], rows[:, 7], np.diag(rows[:, 8]+floor**2)), int(rows[:, 9].sum())


def velocities(data, gp=True, include_low_precision=False):
    hires = np.array([list(map(float, row.split()[1:])) for row in (data/"hires.tsv").read_text().splitlines()
                      if row.startswith("HIP66074")])
    if not include_low_precision:
        hires = hires[abs(hires[:, 0]-2455042.76395) > 1e-5]
    harps = np.loadtxt(data/"harpsn.csv", delimiter=",", skiprows=1)
    t = np.r_[hires[:, 0], Time(harps[:, 0]+2400000, format="jd", scale="utc").tdb.jd]
    group = np.arange(len(t)) >= len(hires)
    d = np.column_stack((~group, group)).astype(float)
    c = np.diag(np.r_[hires[:, 2]**2+7.6**2, harps[:, 2]**2+(1.6 if gp else 3.3)**2])
    if gp:
        delta = t[group, None]-t[group]
        c[np.ix_(group, group)] += 2.9**2*np.exp(-.5*(delta/603.)**2
                                               -np.sin(np.pi*delta/34.9)**2/(2*.66**2))
    return Series(t, d, np.r_[hires[:, 1], harps[:, 1]], c)


def anomaly(time, p, e, tp):
    mean = (2*np.pi*(time-tp)/p+np.pi)%(2*np.pi)-np.pi
    q = mean+np.sign(mean)*.85*e
    for _ in range(30):
        z = (q-e*np.sin(q)-mean)/(1-e*np.cos(q))
        q -= z
        if np.max(abs(z)) < 2e-13:
            return q
    raise ValueError("Kepler solver did not converge")


def physical(parameters, t_rv, t_ast=None, design=None, star_mass=MASS_STAR):
    period, e, omega, peri_offset, mass, cosi, node = parameters
    sini = np.sqrt(1-cosi**2)
    companion_kg = mass*M_jup.value
    total_kg = star_mass*M_sun.value+companion_kg
    psec = period*86400.
    axis = (G.value*total_kg*(psec/(2*np.pi))**2)**(1/3)*companion_kg/total_kg
    k = 2*np.pi*axis*sini/(psec*np.sqrt(1-e*e))
    tp = PERI_CENTER+peri_offset
    er = anomaly(t_rv, period, e, tp)
    nu = np.arctan2(np.sqrt(1-e*e)*np.sin(er), np.cos(er)-e)
    rv = k*(np.cos(omega+nu)+e*np.cos(omega))
    if t_ast is None:
        return rv, None, k, axis/au.value*PARALLAX
    eg = anomaly(t_ast, period, e, tp)
    x, y = np.cos(eg)-e, np.sqrt(1-e**2)*np.sin(eg)
    u, v = np.cos(omega)*x-np.sin(omega)*y, (np.sin(omega)*x+np.cos(omega)*y)*cosi
    east, north = np.sin(node)*u+np.cos(node)*v, np.cos(node)*u-np.sin(node)*v
    sky = axis/au.value*PARALLAX*(design[:, 0]*east+design[:, 1]*north)
    return rv, sky, k, axis/au.value*PARALLAX


class Projection:
    def __init__(self, series):
        self.series = series
        chol = np.linalg.cholesky(series.cov)
        self.white = solve_triangular(chol, np.eye(len(series.t)), lower=True)
        self.wd = self.white@series.design
        q = np.linalg.qr(self.wd)[0]
        self.project = (np.eye(len(series.t))-q@q.T)@self.white

    def residual(self, signal):
        return self.project@(self.series.value-signal)

    def nuisance(self, signal):
        return np.linalg.lstsq(self.wd, self.white@(self.series.value-signal), rcond=None)[0]


class Model:
    def __init__(self, rv, sky, star_mass=MASS_STAR):
        self.rv = Projection(rv)
        self.sky = Projection(sky) if sky is not None else None
        self.star_mass = star_mass

    def predictions(self, theta):
        s = self.sky.series if self.sky else None
        return physical(theta, self.rv.series.t, s.t if s else None, s.design if s else None, self.star_mass)

    def residual(self, theta):
        rv, sky, _, _ = self.predictions(theta)
        residual = self.rv.residual(rv)
        return np.r_[residual, self.sky.residual(sky)] if self.sky else residual

    def fit(self, starts, mass=None):
        vary = np.ones(len(LOW), dtype=bool)
        vary[4] = mass is None
        lower, upper = np.asarray(LOW)[vary], np.asarray(HIGH)[vary]
        results = []
        for initial in starts:
            full = np.array(initial, dtype=float)
            if mass is not None:
                full[4] = mass
                # Estimate K from the RV solution and put the fixed-mass fit at that scale.
                k = self.predictions(initial)[2]
                edge_k = self.predictions([*full[:5], 0., full[6]])[2]
                full[5] = np.copysign(np.sqrt(max(.002, 1-(k/edge_k)**2)), full[5])
            def trial(values):
                full[vary] = values
                return self.residual(full)
            fit = least_squares(trial, np.clip(full[vary], lower+1e-8, upper-1e-8),
                                bounds=(lower, upper), x_scale="jac", max_nfev=70,
                                ftol=3e-9, xtol=3e-9, gtol=3e-8)
            full[vary] = fit.x
            results.append((float(2*fit.cost), full.copy()))
        return sorted(results, key=lambda row: row[0])

    def summary(self, theta):
        rv, sky, k, axis = self.predictions(theta)
        r = self.rv.residual(rv)
        result = dict(parameters=theta.tolist(), rv_chi2=float(r@r), k_m_s=k, axis_mas=axis,
                      offsets=self.rv.nuisance(rv).tolist())
        if self.sky:
            a = self.sky.residual(sky)
            result.update(astrometry_chi2=float(a@a), astrometry_nuisance=self.sky.nuisance(sky).tolist())
        result["chi2"] = result["rv_chi2"]+result.get("astrometry_chi2", 0)
        return result


def scan_rv(rv):
    projection = Projection(rv)
    seed = [.948, -2.7, 0.]
    bound = ([.85, -3.2, -2.5], [.985, -2., 2.5])

    def fit(p, free):
        def signal(theta):
            e, w, tp = theta[:3]
            period = theta[-1] if free else p
            s, *_ = physical([period, e, w, tp, 1., 0., 0.], rv.t)
            return s
        def residual(theta):
            s = projection.project@signal(theta)
            y = projection.project@rv.value
            return y-s*((s@y)/(s@s))
        bounds = (bound[0]+[200.], bound[1]+[500.]) if free else bound
        result = least_squares(residual, [*seed, p] if free else seed, bounds=bounds,
                               x_scale="jac", max_nfev=80)
        return float(2*result.cost), result.x

    grid = np.arange(200.25, 500, 1.)
    scores = [fit(p, False)[0] for p in grid]
    minima = []
    for index, score in enumerate(scores):
        if score > min(scores[max(index-1, 0)], scores[min(index+1, len(grid)-1)]):
            continue
        cost, (e, omega, tp, p) = fit(grid[index], True)
        minima.append({"chi2": cost, "parameters": [p, e, omega, tp]})
    unique = []
    for candidate in sorted(minima, key=lambda row: row["chi2"]):
        if all(abs(candidate["parameters"][0]-row["parameters"][0]) > .5 for row in unique):
            unique.append(candidate)
    return unique


def seeds_for(model, modes, mass):
    for row in modes:
        p, e, w, tp = row["parameters"]
        # Initialize each sense of motion at the observed RV amplitude.
        edge_k = model.predictions([p, e, w, tp, mass, 0., 0.])[2]
        cosine = np.sqrt(max(.002, 1-(93.9/edge_k)**2))
        for i in (-cosine, cosine):
            trial = [[p, e, w, tp, mass, i, node] for node in np.arange(-np.pi, np.pi, np.pi/4)]
            yield min(trial, key=lambda v: np.sum(model.residual(v)**2))

def run(data):
    rv = velocities(data)
    modes = scan_rv(rv)
    rv_min = modes[0]["chi2"]
    relevant = [row for row in modes if row["chi2"]-rv_min < 38]
    output = {"rv_modes": modes, "rv_count": len(rv.t), "fits": {}}
    for floor, gp in [*((floor, True) for floor in FLOORS), (.05, False)]:
        sky, ccd = astrometry(data/"gaia.fits", floor)
        spectroscopy = rv if gp else velocities(data, gp=False, include_low_precision=True)
        model = Model(spectroscopy, sky)
        seeds = list(seeds_for(model, relevant, 1.))
        best = model.fit(seeds)[0][1]
        result = model.summary(best)
        print(floor, gp, "best", result, flush=True)
        profiles = []
        for mass in MASSES:
            conditioned = model.fit([best, *seeds_for(model, relevant, mass)], mass=mass)[0][1]
            point = model.summary(conditioned)
            profiles.append(point)
            print(floor, gp, mass, point["chi2"]-result["chi2"], point["parameters"][0], flush=True)
        output["fits"][f"{floor:g}-{'gp' if gp else 'white'}"] = {
            "best": result, "profile": profiles, "null_sky_chi2": float(np.sum(model.sky.residual(0.)**2))}
        output.update(gaia_visits=len(sky.t), gaia_ccds=ccd, gaia_span_bjd=[float(sky.t.min()), float(sky.t.max())])
    # Hold every third visit out of the sky fit, spreading the test over the mission.
    sky, _ = astrometry(data/"gaia.fits", .05)
    test = np.arange(len(sky.t)) % 3 == 2
    train = Model(rv, sky.subset(~test))
    held = sky.subset(test)
    forecast = {}
    for title, mass in [("free", None), ("five_jupiters", 5.)]:
        optimum = train.fit(list(seeds_for(train, relevant, 1. if mass is None else mass)), mass=mass)[0][1]
        snapshot = train.summary(optimum)
        _, a, _, _ = physical(optimum, rv.t, held.t, held.design)
        residual = held.value-held.design@np.array(snapshot["astrometry_nuisance"])-a
        forecast[title] = {"fit": snapshot, "test_visits": len(held.t),
                           "test_chi2": float(residual@np.linalg.solve(held.cov, residual))}
    output["sky_holdout"] = forecast
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"results.json")
    args = parser.parse_args()
    args.output.write_text(json.dumps(run(ROOT/"data"), sort_keys=True, indent=2)+"\n",
                           encoding="ascii", newline="\n")
