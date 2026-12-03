"""Replay HD 111232 using an independent Kepler solver and geometric projection."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from astropy.time import Time
import numpy as np
from scipy.spatial.transform import Rotation

from fit_gaia import by_visit, read_data
from joint_orbit import read_rv
from prepare_joint_rv import prepare

ROOT = Path(__file__).resolve().parent
REF = 2457936.875
PARALLAX = 34.45
AU_METRES = 149597870700.
PC_METRES = 648000/np.pi*AU_METRES
SEC_YEAR = 365.25*86400
FLOORS = {"CORALIE": 5., "HARPS-pre": 3., "HARPS-post": 3.}


def assert_close(actual, expected, tol=2e-6):
    np.testing.assert_allclose(actual, expected, atol=tol, rtol=0.)


def geometric_model(vector, epochs, scan=None):
    log_days, e, omega, mean_at_ref, cos_i, node = vector
    period_days = np.exp(log_days)
    phase = np.remainder(mean_at_ref+2*np.pi*(epochs-REF)/period_days, 2*np.pi)
    low, high = np.zeros_like(phase), np.full_like(phase, 2*np.pi)
    for _ in range(55):
        mid = (low+high)/2
        left = mid-e*np.sin(mid) < phase
        low = np.where(left, mid, low)
        high = np.where(left, high, mid)
    q = (low+high)/2
    nu = np.arctan2(np.sqrt(1-e*e)*np.sin(q), np.cos(q)-e)
    if scan is None:
        return np.cos(nu+omega)+e*np.cos(omega)
    # Use a (north, east, receding) coordinate convention and standard z-x-z rotations.
    p = np.column_stack((np.cos(q)-e, np.sqrt(1-e*e)*np.sin(q), np.zeros(len(q))))
    rotation = Rotation.from_euler("ZXZ", [node, np.arccos(cos_i), omega])
    xyz = rotation.apply(p)
    k_in_mas = PARALLAX/AU_METRES*period_days*86400*np.sqrt(1-e*e)/(2*np.pi*np.sqrt(1-cos_i*cos_i))
    return k_in_mas*np.sum(xyz[:, :2]*scan[:, [1, 0]], axis=1)


def secular_rv(time):
    distance = 1000/PARALLAX*PC_METRES
    v_t = .1159/3600*np.pi/180*distance/SEC_YEAR
    return v_t*v_t/distance*(time-REF)*86400


def independent_fit(rv, gaia, result, sky_floor=.025, velocity_scale=1.):
    theta = np.asarray(result["parameter_vector"]).reshape(-1, 6)
    rv_orbit = np.column_stack([geometric_model(p, rv.time) for p in theta])
    names = np.unique(rv.group)
    groups = rv.group[:, None] == names
    sigma_r = np.hypot(rv.error, velocity_scale*np.array([FLOORS[n] for n in rv.group]))
    v = rv.value-secular_rv(rv.time)
    first = np.c_[rv_orbit, groups]
    count = len(rv.time)
    if gaia is None:
        design, observed, sigma = first, v, sigma_r
    else:
        sky_orbit = np.column_stack([geometric_model(p, gaia.time, gaia.design[:, :2]) for p in theta])
        nuisance = gaia.design[:, :6].copy()
        perspective = -104550*SEC_YEAR/PC_METRES*PARALLAX/1000
        nuisance[:, 3:5] += 2*perspective*gaia.design[:, 6:8]
        design = np.vstack((np.c_[first, np.zeros((count, 6))],
                            np.c_[sky_orbit, np.zeros((len(gaia.time), len(names))), nuisance]))
        observed = np.r_[v, gaia.value]
        sigma = np.r_[sigma_r, np.hypot(gaia.error, sky_floor)]
    beta = np.linalg.lstsq(design/sigma[:, None], observed/sigma, rcond=None)[0]
    residual = observed-design@beta
    weighted = residual/sigma
    assert_close(beta[:2], result["signed_amplitude_m_s"], tol=2e-4)
    assert_close(beta[2:2+len(names)], [result["rv_offsets_m_s"][name] for name in names], tol=2e-4)
    assert_close(weighted@weighted, result["chi2"], tol=2e-5)
    assert_close(weighted[:count]@weighted[:count], result["rv_chi2"], tol=2e-5)
    assert_close(np.sqrt(np.mean(residual[:count]**2)), result["rv_rms_m_s"])
    if gaia is not None:
        assert_close(weighted[count:]@weighted[count:], result["gaia_chi2"])
        assert_close(np.sqrt(np.mean(residual[count:]**2)), result["gaia_rms_mas"])
    return beta


def report(path, inputs):
    with TemporaryDirectory() as temp:
        temp = Path(temp)
        prepare(inputs/"joint-rv/raw", temp)
        for name in ["rv-eso.csv", "rv-serval.csv", "rv-sources.json"]:
            if (temp/name).read_bytes() != (inputs/"joint-rv"/name).read_bytes():
                raise ValueError(f"RV extraction mismatch for {name}")
    saved = json.loads(path.read_text(encoding="ascii"))
    gaia = by_visit(read_data(inputs/"hd111232.csv"))
    rv = read_rv(inputs/"joint-rv/rv-eso.csv")
    use = rv.group != "MIKE"
    main = rv.select(use)
    independent_fit(main, gaia, saved["joint"])
    for point in saved["profile"]:
        independent_fit(main, gaia, point)
    alternative = read_rv(inputs/"joint-rv/rv-serval.csv")
    independent_fit(alternative.select(use), gaia, saved["sensitivities"]["serval_hybrid"])
    independent_fit(main, gaia, saved["sensitivities"]["larger_floors"], .05, 1.5)
    independent_fit(rv.select(np.char.startswith(rv.group, "HARPS")), gaia, saved["sensitivities"]["harps_only"])
    independent_fit(main, None, saved["sensitivities"]["rv_only"])
    split = main.time >= Time("2019-01-01", scale="utc").tdb.jd
    held = main.select(split)
    for case in saved["training_through_2018"].values():
        fit = case["training"]
        independent_fit(main.select(~split), gaia, fit)
        pred = sum(k*geometric_model(p, held.time) for k, p in
                   zip(fit["signed_amplitude_m_s"], np.array(fit["parameter_vector"]).reshape(2, 6), strict=True))
        z = held.value-pred-secular_rv(held.time)-fit["rv_offsets_m_s"]["HARPS-post"]
        assert_close(np.sqrt(np.mean(z*z)), case["withheld"]["HARPS-post"]["rms_m_s"])
    print(f"HD 111232 independent verification passed for {len(saved['profile'])} periods, four sensitivity fits and three RV forecasts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=ROOT/"data/joint-orbit.json")
    args = parser.parse_args()
    report(args.results, ROOT/"data")
