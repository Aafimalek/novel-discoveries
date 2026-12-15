"""Extract relative velocities directly from wavelength bins and test the sky orbit."""

import csv
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.ndimage import gaussian_filter1d
from scipy.optimize import minimize_scalar

from check import IDS, ROOT, astrometry, fit, project, read, rv, scan, verify

WAVE = 846 + np.arange(961) * 0.025
CA = np.array([850.035, 854.444, 866.452])
C = 299792.458
GRID = np.arange(-65, 81, 0.25)
EPOCH = 2739.375


def flux(tag):
    rows = read(ROOT / f"{tag}-flux.csv")
    table = {r["transit_id"]: r for r in rows}
    order = [
        r["transit_id"]
        for r in read(ROOT / f"{tag}-rv.csv")
        if r["rv_validity_flag"] == "true"
    ]
    assert set(order) == set(table) and len(order) == len(table) == len(rows)
    assert all(r["source_id"] == IDS["AB".index(tag)] for r in rows)
    return np.array([[table[i][f"f{j}"] for j in range(961)] for i in order], float)


def highpass(y, width):
    y = np.nan_to_num(y, nan=1.0)
    return y - gaussian_filter1d(y, width, axis=-1)


def shifts(mask=0.4, width=2.5, core=11):
    # No B velocities or orbital elements enter these two estimators.
    a, b = flux("A"), flux("B")
    near = np.min(abs(WAVE[:, None] - CA), axis=1)
    keep = (near > mask) & (WAVE > 846.5) & (WAVE < 869.5)
    # The +14 km/s convention only sets the origin of relative shifts.
    ref = highpass(np.nanmedian(a, axis=0), 6)
    h = CubicSpline(WAVE, ref)(WAVE[None, :] * (1 - (GRID[:, None] - 14) / C))
    ccf = highpass(b, 6)[:, keep] @ h[:, keep].T / np.linalg.norm(h[:, keep], axis=1)
    # Bright cores inside the broad absorption troughs give a second velocity proxy.
    velocity = C * (WAVE[:, None] / CA - 1)
    kernel = np.exp(-0.5 * ((velocity[:, :, None] - GRID) / core) ** 2).sum(axis=1)
    bright = highpass(b, width) @ kernel

    def peak(score):
        idx = score.argmax(axis=1)
        assert np.all((idx > 0) & (idx < len(GRID) - 1))
        return GRID[idx]

    return peak(ccf), peak(bright)


def regress(t, y, z, train, seed, harmonic=False):
    """Optimize the fast period locally on training data, with or without a slow term."""

    def solve(p):
        phase = 2 * np.pi * t / p
        d = np.c_[np.ones(len(t)), np.cos(phase), np.sin(phase)]
        if harmonic:
            d = np.c_[d, np.cos(2 * phase), np.sin(2 * phase)]
        if z is not None:
            d = np.c_[d, z]
        coef = np.linalg.lstsq(d[train], y[train], rcond=None)[0]
        resid = y - d @ coef
        return resid[train] @ resid[train], resid, coef

    res = minimize_scalar(
        lambda p: solve(p)[0],
        bounds=(seed - 0.002, seed + 0.002),
        method="bounded",
        options={"xatol": 1e-11},
    )
    assert res.success
    _, resid, coef = solve(res.x)
    return resid, coef, res.x


def rms(r):
    return np.sqrt(np.mean(r * r))


def blocked(t, y, z, seed, groups, harmonic=False):
    errors = np.empty((2, len(t)))
    scales = []
    wins = 0
    for g in np.unique(groups):
        test = groups == g
        for i, reg in enumerate((None, z)):
            r, c, _ = regress(t, y, reg, ~test, seed, harmonic)
            errors[i, test] = r[test]
        scales.append(c[-1])
        wins += int(rms(errors[1, test]) < rms(errors[0, test]))
    return errors, wins, np.array(scales)


def main(path):
    verify()
    t, archive, _err = rv("B")
    assert np.all(np.diff(t) > 0)
    groups = np.cumsum(np.r_[0, np.diff(t) > 1])
    t = t - EPOCH
    orbit = fit(astrometry("B"))
    z, K, _ = project(orbit, t)
    seed = scan(rv("B"))[0]
    weak, bright = shifts()
    assert len(weak) == 24 and len(flux("A")) == 18
    print(
        f"18 A + 24 B spectra. {groups.max() + 1} B groups. Sky template K={K:.3f} km/s"
    )
    cols = {"t_minus_J2017.5": t, "group": groups, "template": z}
    for name, y in [("archive", archive), ("other", weak), ("cores", bright)]:
        cols[name] = y
        period, power = scan([t, y, np.ones_like(t)])
        print(f"{name} equal weights peak={period:.7f} d power={power:.5f}")
        for harmonic in [False, True]:
            full = np.ones(len(t), bool)
            r, c, p = regress(t, y, z, full, seed, harmonic)
            errors, wins, scales = blocked(t, y, z, seed, groups, harmonic)
            print(
                f"  harmonic={harmonic} P={p:.7f} fast K={np.linalg.norm(c[1:3]):.3f} scale={c[-1]:.3f} slow K={abs(c[-1]) * K:.3f} fit RMS={rms(r):.3f}"
            )
            print(
                f"  held-out RMS {rms(errors[0]):.3f} -> {rms(errors[1]):.3f}  wins={wins}/{groups.max() + 1} scale range={min(scales):.3f}..{max(scales):.3f}"
            )
            if not harmonic:
                cols[name + "_fast_error"], cols[name + "_both_error"] = errors
            if name != "archive":
                assert abs(period - seed) < 0.001 and power > 0.95
                assert rms(errors[1]) < rms(errors[0]) and min(scales) * max(scales) > 0
        # Half-open grid of offsets in mean anomaly. Every offset gets a free signed scale.
        scores = []
        for f in np.arange(180) / 180:
            shifted = project(orbit, t + orbit[0][0] * f)[0]
            scores.append(rms(regress(t, y, shifted, full, seed)[0]))
        print(
            f"  phase check: {np.sum(np.array(scores) < scores[0])}/179 shifted templates fit better, best offset={np.argmin(scores) * 2} deg"
        )
    print(f"Correlation between extractions={np.corrcoef(weak, bright)[0, 1]:.4f}")
    for label, other in [("narrow", shifts(0.35, 2, 9)), ("wide", shifts(0.55, 3, 13))]:
        for name, y in zip(["other", "cores"], other):
            errors, _, scales = blocked(t, y, z, seed, groups)
            print(
                f"{label} {name} held-out RMS {rms(errors[0]):.3f} -> {rms(errors[1]):.3f}, median scale={np.median(scales):.3f}"
            )
    with path.open("w", newline="", encoding="ascii") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(cols)
        writer.writerows([[f"{v:.6f}" for v in row] for row in zip(*cols.values())])
    print(
        "PASS: two spectral estimators recover the fast cycle and improve grouped predictions with the sky template."
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
