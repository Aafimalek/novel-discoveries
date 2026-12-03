"""Verify the HIP 66074 mass profile with independent geometry and GLS."""
import argparse
import json
from pathlib import Path

from astropy import constants as con
import numpy as np
from scipy.spatial.transform import Rotation

from fit import astrometry, velocities, PERI_CENTER

ROOT = Path(__file__).resolve().parent


def kepler_coordinates(time, period, e, tp):
    phase = np.remainder(time-tp, period)/period*2*np.pi
    lo, hi = np.zeros_like(phase), np.full_like(phase, 2*np.pi)
    for _ in range(54):
        middle = (lo+hi)/2
        inside = middle-e*np.sin(middle) < phase
        lo = np.where(inside, middle, lo)
        hi = np.where(inside, hi, middle)
    q = (lo+hi)/2
    np.testing.assert_allclose(q-e*np.sin(q), phase, atol=2e-14, rtol=0)
    return q


def direct_gls(series, signal):
    values = series.value-signal
    inverse = np.linalg.solve(series.cov, np.c_[series.design, values])
    beta = np.linalg.solve(series.design.T@inverse[:, :-1], series.design.T@inverse[:, -1])
    residual = values-series.design@beta
    return beta, residual@np.linalg.solve(series.cov, residual)


def sky_signal(theta, series, axis):
    p, ecc, omega, tp, _, cosi, node = theta
    q = kepler_coordinates(series.t, p, ecc, PERI_CENTER+tp)
    xy = np.column_stack((np.cos(q)-ecc, np.sqrt(1-ecc**2)*np.sin(q), np.zeros(len(q))))
    p_rotated = Rotation.from_euler("ZXZ", [node, np.arccos(cosi), omega]).apply(xy)
    return axis*(p_rotated[:, 1]*series.design[:, 0]+p_rotated[:, 0]*series.design[:, 1])


def independently_score(result, rv, sky):
    p, e, w, tp, m, cosi, _ = result["parameters"]
    # Use gravitational parameters directly rather than G times SI masses.
    mu_star, mu_body = .705*con.GM_sun.value, m*con.GM_jup.value
    seconds = p*86400
    a_star = (seconds/(2*np.pi))**(2/3)*mu_body/(mu_star+mu_body)**(2/3)
    alpha = 28.1847*a_star/149597870700.
    k = 2*np.pi*a_star*np.sqrt((1-cosi**2)/(1-e**2))/seconds
    # The conversion to true anomaly uses a half-angle implementation.
    q = kepler_coordinates(rv.t, p, e, PERI_CENTER+tp)
    f = 2*np.arctan2(np.sqrt(1+e)*np.sin(q/2), np.sqrt(1-e)*np.cos(q/2))
    doppler = k*(np.cos(f+w)+e*np.cos(w))
    vcoef, vc = direct_gls(rv, doppler)
    acoef, ac = direct_gls(sky, sky_signal(result["parameters"], sky, alpha))
    for actual, expected in [(k, result["k_m_s"]), (alpha, result["axis_mas"]),
                             (vc, result["rv_chi2"]), (ac, result["astrometry_chi2"]),
                             (vc+ac, result["chi2"]),
                             (vcoef, result["offsets"]), (acoef, result["astrometry_nuisance"])]:
        np.testing.assert_allclose(actual, expected, rtol=0., atol=2e-6)
    return acoef


def verify(path):
    results = json.loads(path.read_text())
    cases = 0
    for name, section in results["fits"].items():
        floor, kind = name.split("-")
        sky, count = astrometry(ROOT/"data/gaia.fits", float(floor))
        rv = velocities(ROOT/"data", gp=kind=="gp", include_low_precision=kind=="white")
        assert (len(sky.t), count) == (86, 752)
        for result in [section["best"], *section["profile"]]:
            independently_score(result, rv, sky)
            cases += 1
        best = section["best"]["chi2"]
        assert min(row["chi2"] for row in section["profile"]) >= best-1e-3
    rv = velocities(ROOT/"data")
    sky, _ = astrometry(ROOT/"data/gaia.fits", .05)
    use = np.arange(len(sky.t))%3 == 2
    test = sky.subset(use)
    for case in results["sky_holdout"].values():
        fit = case["fit"]
        coeff = independently_score(fit, rv, sky.subset(~use))
        err = test.value-test.design@coeff-sky_signal(fit["parameters"], test, fit["axis_mas"])
        np.testing.assert_allclose(err@np.linalg.solve(test.cov, err), case["test_chi2"],
                                   rtol=0, atol=2e-6)
    print(f"HIP 66074 independent verification passed for {cases} joint solutions and both sky forecasts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, nargs="?", default=ROOT/"results.json")
    verify(parser.parse_args().results)
