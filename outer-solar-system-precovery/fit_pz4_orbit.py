"""Fit 2023 PZ4 from topocentric optical astrometry with a Newtonian planetary ephemeris."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

import astropy.units as u
from astropy.coordinates import EarthLocation
from astropy.time import Time
from astropy.utils import iers
from jplephem.spk import SPK
import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.linalg import cholesky, solve_triangular
from scipy.optimize import least_squares


AU_KM = 149597870.7
C_AU_DAY = 299792.458 * 86400 / AU_KM
ARCSEC_PER_RAD = 3600*180/np.pi
BODY_IDS = (10, 1, 2, 399, 301, 4, 5, 6, 7, 8, 9)
SCALES = np.array([0.3]*3 + [0.001]*3)
IERS_ELLIPSOID_RADIUS_M = 6378137.0
OBLIQUITY = np.deg2rad(84381.448/3600)
ECLIPTIC_NORTH = np.array([0.0, -np.sin(OBLIQUITY), np.cos(OBLIQUITY)])
SEPTEMBER_TIME = "2022-09-15T04:37:31.280"


def read_json(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def differential(function, x, step=2e-6):
    offsets = np.eye(len(x))*step
    return np.column_stack([(function(x+h)-function(x-h))/(2*step) for h in offsets])


def unit_vector(ra_dec):
    ra, dec = ra_dec.T
    return np.column_stack([np.cos(ra)*np.cos(dec), np.sin(ra)*np.cos(dec), np.sin(dec)])


def angles(vectors):
    x, y, z = vectors.T
    return np.column_stack([np.arctan2(y, x) % (2*np.pi), np.arctan2(z, np.hypot(x, y))])


def tangent_residual(predicted, measured):
    ra_offset = (predicted[:, 0]-measured[:, 0]+np.pi) % (2*np.pi)-np.pi
    return np.column_stack([ra_offset*np.cos(measured[:, 1]), predicted[:, 1]-measured[:, 1]])*ARCSEC_PER_RAD


def get_times(rows):
    return Time([Time(r["obstime"].removesuffix("Z"),format="isot",
                      scale=r.get("timescale","utc")).tdb for r in rows])


def astrometric_input(rows):
    return np.deg2rad(np.array([(float(row["ra"]), float(row["dec"])) for row in rows]))


def read_gravity(path):
    values = {}
    for body, value in re.findall(r"BODY(\d+)_GM\s*=\s*\(\s*([0-9.E+D-]+)", path.read_text()):
        values[int(body)] = float(value.replace("D", "E"))*86400**2/AU_KM**3
    return np.array([values[i] for i in BODY_IDS])


def observatory(path):
    site = read_json(path)
    lon = np.deg2rad(float(site["longitude"]))
    xy = float(site["rhocosphi"])*IERS_ELLIPSOID_RADIUS_M
    z = float(site["rhosinphi"])*IERS_ELLIPSOID_RADIUS_M
    return EarthLocation.from_geocentric(xy*np.cos(lon), xy*np.sin(lon), z, unit=u.m)


class Dynamics:
    def __init__(self, data, rows, forecast_rows, fine):
        self.epoch = float(round(np.mean(get_times(rows).tdb.jd)))
        self.ephem_path = data/"de440s.bsp"
        self.grav_path = data/"gm_de440.tpc"
        self.gm = read_gravity(self.grav_path)
        all_times = get_times(rows+forecast_rows).tdb.jd
        self.fine = fine
        step = 0.5 if fine else 1.0
        grid = np.arange(np.floor(min(all_times))-3, np.ceil(max(all_times))+3, step)
        with SPK.open(self.ephem_path) as spk:
            emb = spk[0, 3].compute(grid)
            samples = []
            for body in BODY_IDS:
                vector = emb+spk[3, body].compute(grid) if body in (399, 301) else spk[0, body].compute(grid)
                samples.append(vector.T/AU_KM)
        self.positions = CubicSpline(grid-self.epoch, np.stack(samples, axis=1), axis=0)
        self.stations = {code: observatory(data/f"station-{code}.json")
                         for code in set(row["stn"] for row in rows+forecast_rows) if code!="500"}

    def inputs(self, rows):
        tdb = get_times(rows)
        times = (tdb.jd1-self.epoch)+tdb.jd2
        loc = self.positions(times)[:, BODY_IDS.index(399)].copy()
        for code, site in self.stations.items():
            mask = np.array([r["stn"] == code for r in rows])
            if mask.any():
                pos, _ = site.get_gcrs_posvel(tdb[mask].utc)
                loc[mask] += pos.xyz.to_value(u.au).T
        return times, loc

    def rhs(self, time, state):
        offset = self.positions(time)-state[:3]
        accel = (self.gm/np.linalg.norm(offset, axis=1)**3) @ offset
        return np.r_[state[3:], accel]

    def predict(self, scaled_state, times, observers):
        state = scaled_state*SCALES
        def propagate(bound):
            solution = solve_ivp(self.rhs, (0.0,bound), state, method="DOP853", dense_output=True,
                                 rtol=5e-13 if self.fine else 5e-12, atol=5e-14,
                                 max_step=12.0 if self.fine else 24.0)
            if not solution.success:
                raise ValueError(solution.message)
            return solution.sol
        backward = propagate(min(-1.0,float(min(times))-2.0))
        forward = propagate(max(1.0,float(max(times))+1.0))
        emission = times.copy()
        for _ in range(4):
            asteroid = np.empty(observers.shape)
            before = emission < 0
            if before.any():
                asteroid[before] = backward(emission[before])[:3].T
            if (~before).any():
                asteroid[~before] = forward(emission[~before])[:3].T
            vectors = asteroid-observers
            next_emission = times-np.linalg.norm(vectors,axis=1)/C_AU_DAY
            if np.max(np.abs(next_emission-emission)) < 1e-10:
                return angles(vectors)
            emission = next_emission
        raise ValueError("Light-time solve did not converge")

    def seed(self, rows, distance):
        times, obs = self.inputs(rows)
        index = int(np.argmin(abs(times)))
        r_obs = obs[index]+distance*unit_vector(astrometric_input(rows))[index]
        r_sun = self.positions(times[index])[0]
        heliocentric = r_obs-r_sun
        tangent = np.cross(ECLIPTIC_NORTH, heliocentric)
        v = tangent/np.linalg.norm(tangent)*np.sqrt(self.gm[0]/np.linalg.norm(heliocentric))
        v += self.positions(times[index], 1)[0]
        return np.r_[r_obs-times[index]*v, v]/SCALES

    def elements(self, scaled_state):
        state = scaled_state*SCALES
        r = state[:3]-self.positions(0.0)[0]
        v = state[3:]-self.positions(0.0, 1)[0]
        rn = np.linalg.norm(r)
        angular_momentum = np.cross(r, v)
        energy = np.dot(v,v)/2-self.gm[0]/rn
        semimajor = -self.gm[0]/(2*energy)
        eccentricity = np.linalg.norm(np.cross(v,angular_momentum)/self.gm[0]-r/rn)
        inclination = np.rad2deg(np.arccos(np.dot(angular_momentum,ECLIPTIC_NORTH)/np.linalg.norm(angular_momentum)))
        return np.array([semimajor, eccentricity, semimajor*(1-eccentricity), inclination])


def measurement_covariance(rows, fallback, nightly):
    cov = np.zeros((2*len(rows),2*len(rows)))
    for i,row in enumerate(rows):
        sigmas = [max(0.04, float(row[k] or fallback)) for k in ("rmsra","rmsdec")]
        cov[2*i:2*i+2,2*i:2*i+2] = np.diag(np.square(sigmas))
        rho = float(row.get("rmscorr") or 0.0)
        cov[2*i,2*i+1] = cov[2*i+1,2*i] = np.prod(sigmas)*rho
    for i,left in enumerate(rows):
        for j,right in enumerate(rows):
            if left["stn"] == right["stn"] and left["obstime"][:10] == right["obstime"][:10]:
                cov[2*i:2*i+2,2*j:2*j+2] += np.eye(2)*nightly**2
    return cov


def fit(dynamics, rows, initial, fallback, nightly):
    covariance = measurement_covariance(rows,fallback,nightly)
    transform = cholesky(covariance,lower=True)
    times, observer = dynamics.inputs(rows)
    measured = astrometric_input(rows)
    def residuals(x):
        return tangent_residual(dynamics.predict(x,times,observer), measured)
    def objective(x):
        return solve_triangular(transform,residuals(x).ravel(),lower=True)
    result = least_squares(objective,initial, jac=lambda x: differential(objective,x),
                           method="lm",ftol=2e-10,xtol=1e-10,gtol=1e-10)
    if not result.success or np.linalg.matrix_rank(result.jac) != 6:
        raise ValueError(result.message)
    _, singular, right = np.linalg.svd(result.jac,full_matrices=False)
    covariance_state = (right.T/singular**2)@right
    elements = dynamics.elements(result.x)
    el_jac = differential(dynamics.elements,result.x)
    element_sigma = np.sqrt(np.diag(el_jac@covariance_state@el_jac.T))
    oc = residuals(result.x)
    return {
        "state": (result.x*SCALES).tolist(), "chi_square": float(np.dot(result.fun,result.fun)),
        "dof": len(result.fun)-6,
        "elements": dict(zip(("semimajor_au","eccentricity","perihelion_au","inclination_deg"),elements)),
        "elements_sigma": dict(zip(("semimajor_au","eccentricity","perihelion_au","inclination_deg"),element_sigma)),
        "rms_arcsec_per_coordinate": float(np.sqrt(np.mean(oc**2))),
        "residuals": [{**{k: row.get(k) for k in ("stn","obstime","obsid")},
                       "predicted_minus_measured_arcsec_xy": xy.tolist()} for row,xy in zip(rows,oc)],
    },result.x,covariance_state


def forecast(dynamics, rows, scaled_state, covariance):
    times, observer = dynamics.inputs(rows)
    prediction = dynamics.predict(scaled_state,times,observer)
    def shift(x):
        return tangent_residual(dynamics.predict(x,times,observer),prediction).ravel()
    jac = differential(shift, scaled_state)
    cov = (jac@covariance@jac.T)
    result = []
    for i,row in enumerate(rows):
        c = cov[2*i:2*i+2,2*i:2*i+2]
        item = {"obstime": row["obstime"], "stn": row["stn"], "timescale": row.get("timescale","utc"),
                "prediction_ra_dec_deg": np.rad2deg(prediction[i]).tolist(),
                "sky_covariance_arcsec2": c.tolist(),
                "principal_sigma_arcsec": np.sqrt(np.linalg.eigvalsh(c)).tolist()}
        if "ra" in row:
            obs = astrometric_input([row])
            oc = -tangent_residual(prediction[i:i+1],obs)[0]
            predictive_cov = c + measurement_covariance([row],0.2,0)
            item["observed_minus_predicted_arcsec_xy"] = oc.tolist()
            item["predictive_distance_sigma"] = float(np.sqrt(oc@np.linalg.solve(predictive_cov,oc)))
        result.append(item)
    return result


def main(args):
    iers.conf.auto_download = False
    rows = read_json(args.mpc)[0]["ADES_DF"]
    if not all(row["provid"] == "2023 PZ4" and row["Obstype"] == "optical" for row in rows):
        raise ValueError("Expected only 2023 PZ4 optical observations")
    archival = read_json(args.archive) if args.archive else []
    if args.september_error is not None:
        if not archival or args.september_error<=0:
            raise ValueError("A positive September error override requires archival astrometry")
        archival[0].update(rmsra=args.september_error,rmsdec=args.september_error)
    probe = {"obstime": SEPTEMBER_TIME+"Z", "stn": "W84"}
    if archival and (archival[0]["obstime"] != probe["obstime"] or archival[0]["stn"] != probe["stn"]):
        raise ValueError("The first archival measurement must be the W84 September 2022 candidate")
    probes = archival if archival else read_json(args.probes) if args.probes else [probe]
    if (probes[0]["obstime"],probes[0]["stn"]) != (probe["obstime"],probe["stn"]):
        raise ValueError("The first prediction must be at the W84 September 2022 epoch")
    dynamics = Dynamics(args.data,rows,probes,args.fine)
    full, state, cov = fit(dynamics,rows,dynamics.seed(rows,args.seed_distance),args.fallback,args.nightly)
    full["archive_predictions"] = forecast(dynamics,probes,state,cov)
    output = {"version":1, "reference_epoch_tdb_jd":dynamics.epoch,
              "ephemeris_sha256":digest(dynamics.ephem_path), "gravity_sha256":digest(dynamics.grav_path),
              "mpc_observations_sha256":digest(args.mpc), "n_catalog":len(rows),
              "station_sha256":{code:digest(args.data/f"station-{code}.json") for code in sorted(dynamics.stations)},
              "fallback_error_arcsec":args.fallback, "nightly_correlated_error_arcsec":args.nightly,
              "seed_distance_au":args.seed_distance,"fine":args.fine,"catalog_only":full}
    if archival:
        plus, plus_state, plus_cov = fit(dynamics,rows+archival[:1],state,args.fallback,args.nightly)
        plus["archive_predictions"] = forecast(dynamics,probes,plus_state,plus_cov)
        output["catalog_plus_september"] = plus
        output["archive_measurements_sha256"] = digest(args.archive)
        output["september_error_override_arcsec"] = args.september_error
    args.output.write_text(json.dumps(output,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    for key in ("catalog_only","catalog_plus_september"):
        if key in output:
            row = output[key]
            print(key,row["rms_arcsec_per_coordinate"],row["chi_square"],row["elements"],row["archive_predictions"][0],
                  flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data",type=Path)
    p.add_argument("mpc",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--archive",type=Path)
    p.add_argument("--probes",type=Path)
    p.add_argument("--fallback",type=float,default=0.15)
    p.add_argument("--nightly",type=float,default=0.05)
    p.add_argument("--seed-distance",type=float,default=40.)
    p.add_argument("--september-error",type=float)
    p.add_argument("--fine",action="store_true")
    main(p.parse_args())
