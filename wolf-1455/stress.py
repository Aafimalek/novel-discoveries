"""Falsification checks for annual aliasing, sky phase and spectral extraction."""

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.ndimage import gaussian_filter1d
from scipy.optimize import brentq

from check import astrometry, fit, project, rv, scan, trial, verify
from spectra import (
    CA,
    EPOCH,
    GRID,
    WAVE,
    C,
    blocked,
    flux,
    highpass,
    regress,
    rms,
    shifts,
)


def sky_checks(tag):
    data = astrometry(tag)
    data = data[:, data[1].argsort()]
    t, tb, a, b, _par, y = data
    groups = np.cumsum(np.r_[0, np.diff(tb) > 1])
    # Compare new predictions with (i) a cubic trajectory plus parallax and
    # (ii) a free annual ellipse with first harmonic plus linear motion/parallax.
    u = t / 365.25
    base = trial(data, [365.25, 0, 0])
    phase = 4 * np.pi * tb / 365.25
    annual = np.c_[
        base, a * np.cos(phase), b * np.cos(phase), a * np.sin(phase), b * np.sin(phase)
    ]
    cubic = np.c_[base[:, :5], a * u**2, b * u**2, a * u**3, b * u**3]
    errors = np.empty((3, len(y)))
    ps = []
    for subset in np.array_split(np.unique(groups), 5):
        test = np.isin(groups, subset)
        p, _, k = fit(data[:, ~test])
        ps.append(p[0])
        errors[0, test] = y[test] - trial(data[:, test], p) @ k
        for j, d in enumerate([cubic, annual], 1):
            coeff = np.linalg.lstsq(d[~test], y[~test], rcond=None)[0]
            errors[j, test] = y[test] - d[test] @ coeff
    print(f"{tag} five chronological blocks. Training periods (d)", np.round(ps, 2))
    scores = [rms(r) for r in errors]
    print("  prediction RMS (mas) orbit, cubic, annual+harmonic", np.round(scores, 4))
    assert scores[0] < min(scores[1:])
    return fit(data)


def separated():
    # Keep the input pixels disjoint even inside the high-pass filters.
    near = np.min(abs(WAVE[:, None] - CA), axis=1)
    y = np.nan_to_num(flux("B"), nan=1)
    keep = (near > 0.5) & (WAVE > 846.5) & (WAVE < 869.5)

    def filtered(w, mask):
        weights = mask.astype(float)
        smoothed = gaussian_filter1d(y * weights, w, axis=1)
        return y[:, mask] - smoothed[:, mask] / gaussian_filter1d(weights, w)[mask]

    ref = highpass(np.nanmedian(flux("A"), axis=0), 6)
    h = CubicSpline(WAVE, ref)(WAVE[None, keep] * (1 - (GRID[:, None] - 14) / C))
    score = filtered(6, keep) @ h.T / np.linalg.norm(h, axis=1)
    inside = near < 0.35
    velocity = C * (WAVE[inside, None] / CA - 1)
    kernels = np.exp(-0.5 * ((velocity[:, :, None] - GRID) / 11) ** 2).sum(axis=1)
    return GRID[score.argmax(1)], GRID[(filtered(2.5, inside) @ kernels).argmax(1)]


def floor_mass(f, primary):
    return brentq(lambda m: m**3 / (m + primary) ** 2 - f, 0, 10)


def a_velocity(orbit):
    """Build the spectral template and fit the A amplitude inside each fold."""
    t, v, _ = rv("A")
    z, K, _ = project(orbit, t - EPOCH)
    groups = np.cumsum(np.r_[0, np.diff(t) > 1])
    a = flux("A")
    keep = (WAVE > 846.5) & (WAVE < 869.5)
    outside = keep & (np.min(abs(WAVE[:, None] - CA), axis=1) > 0.4)
    errors = np.empty((4, 2, len(t)))
    scales = []
    for g in np.unique(groups):
        test = groups == g
        ref = highpass(np.nanmedian(a[~test], axis=0), 6)
        h = CubicSpline(WAVE, ref)(WAVE[None, :] * (1 - (GRID[:, None] - 14) / C))
        velocities = [v]
        for m in [keep, outside, keep & ~outside]:
            ccf = highpass(a, 6)[:, m] @ h[:, m].T / np.linalg.norm(h[:, m], axis=1)
            velocities.append(GRID[ccf.argmax(1)])
        slopes = []
        for j, y in enumerate(velocities):
            slope, intercept = np.polyfit(z[~test], y[~test], 1)
            slopes.append(slope)
            errors[j, 0, test] = y[test] - np.mean(y[~test])
            errors[j, 1, test] = y[test] - intercept - slope * z[test]
        scales.append(slopes)
    for name, (base, both), coeff in zip(
        ["archive", "full", "other", "Ca windows"], errors, np.array(scales).T
    ):
        print(
            f"A {name} {len(scales)} groups RMS {rms(base):.3f} -> {rms(both):.3f} median |K|={abs(np.median(coeff)) * K:.3f} km/s"
        )


def main():
    verify()
    a, b = map(sky_checks, "AB")
    a_velocity(a)
    t, v, s = rv("B")
    seed = scan(rv("B"))[0]
    t = t - EPOCH
    z = project(b, t)[0]
    groups = np.cumsum(np.r_[0, np.diff(t) > 1])
    weak, cores = shifts()
    separate = separated()
    for label, mask, values in [
        ("disjoint", s > 0, separate),
        ("archive sigma < 3", s < 3, [v, weak, cores]),
        ("all", s > 0, [v, weak, cores]),
    ]:
        for name, y in zip(["archive", "other", "cores"][-len(values) :], values):
            errors, _, scales = blocked(t[mask], y[mask], z[mask], seed, groups[mask])
            print(
                f"{label} {name} RMS {rms(errors[0]):.3f} -> {rms(errors[1]):.3f} median scale {np.median(scales):.3f}"
            )
            if label == "all":
                # Use alternate slow waveforms with the same parameter count.
                controls = [
                    project(a, t)[0],
                    t,
                    np.sin(2 * np.pi * t / 365.25),
                    np.cos(2 * np.pi * t / 365.25),
                ]
                print(
                    "  control RMS (A orbit, linear, annual sine, annual cosine)",
                    np.round(
                        [rms(blocked(t, y, x, seed, groups)[0][1]) for x in controls], 3
                    ),
                )
                if name != "archive":
                    _, c, p = regress(t, y, z, mask, seed)
                    f = 1.03615e-7 * p * np.linalg.norm(c[1:3]) ** 3
                    print(
                        f"  circular mass function {f:.5f} solar. Minimum masses at 0.4, 0.6 solar",
                        np.round([floor_mass(f, m) for m in [0.4, 0.6]], 3),
                    )
            if label == "disjoint":
                assert rms(errors[1]) < rms(errors[0])
    for tag, result in zip("AB", [a, b]):
        p, _, k = result
        axis = np.linalg.svd(k[-4:].reshape(2, 2), compute_uv=False)[0] / k[4]
        f = axis**3 / (p[0] / 365.25) ** 2
        print(
            f"{tag} photocentre function {f:.6f} solar. Dark companion at 0.4, 0.6 solar",
            np.round([floor_mass(f, m) for m in [0.4, 0.6]], 3),
        )
    print(
        "PASS: orbit predictions beat both sky controls. Disjoint pixels retain the spectral gain."
    )


if __name__ == "__main__":
    main()
