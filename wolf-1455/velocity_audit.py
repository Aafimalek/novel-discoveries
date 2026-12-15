"""Re-estimate B's relative shifts using B alone, then predict held-out flux."""

import numpy as np
from scipy.interpolate import CubicSpline

from check import astrometry, fit, project, rv, scan, verify
from spectra import CA, EPOCH, WAVE, C, flux, highpass, regress, rms, shifts

GRID = np.arange(-80, 81, dtype=float)


def normalized(a):
    return a / np.linalg.norm(a, axis=-1, keepdims=True)


def learn(bank, groups, train):
    # Every training visit is compared with a template that omits its group.
    # The test rows cannot contribute to any template or normalization.
    n = len(train)
    weights = ((groups[:, None] != groups[None, :]) & train[None, :]).astype(float)
    vel = np.zeros(n)
    for _ in range(8):
        samples = bank[np.arange(n), np.rint(vel).astype(int) + 80]
        refs = normalized(weights @ samples)
        scores = np.einsum("ijk,ik->ij", bank, refs)
        j = scores.argmax(1)
        assert min(j) > 0 and max(j) < len(GRID) - 1
        left, center, right = scores[
            np.arange(n)[:, None], j[:, None] + np.arange(-1, 2)
        ].T
        vel = GRID[j] + 0.5 * (left - right) / (left + right - 2 * center)
        vel -= vel[train].mean()
    return vel


def self_test(t, groups, z, seed, bank):
    full = np.ones(len(t), bool)
    y = learn(bank, groups, full)
    period, power = scan([t, y, np.ones_like(t)])
    errors = np.empty((2, len(t)))
    scales = []
    for group in np.unique(groups):
        test = groups == group
        proxy = learn(bank, groups, ~test)
        for i, reg in enumerate([None, z]):
            residual, c, _ = regress(t, proxy, reg, ~test, seed)
            errors[i, test] = residual[test]
        scales.append(c[-1])
    return period, power, y, errors, np.array(scales)


def score_pixels(signal, train, velocity, mask):
    # Align TRAINING spectra according to each model, predict in the detector grid.
    rest = np.array(
        [
            CubicSpline(WAVE, row)(WAVE * (1 + shift / C))
            for row, shift in zip(signal[train], velocity[train])
        ]
    )
    ref = CubicSpline(WAVE, rest.mean(0))
    pred = ref(WAVE[None, mask] * (1 - velocity[~train, None] / C))
    return ((signal[~train][:, mask] - pred) ** 2).sum(1)


def main():
    verify()
    t, v, s = rv("B")
    groups = np.cumsum(np.r_[0, np.diff(t) > 1])
    seed = scan(rv("B"))[0]
    epoch = np.argmax(s)
    print(
        f"Largest published error visit t={t[epoch]:.6f} published={v[epoch]:.3f} sigma={s[epoch]:.3f}"
    )
    t = t - EPOCH
    z = project(fit(astrometry("B")), t)[0]
    signal = highpass(flux("B"), 5)
    near = np.min(abs(WAVE[:, None] - CA), axis=1)
    window = (WAVE > 846.6) & (WAVE < 869.5)
    domains = {
        "blue": window & (near > 0.6) & (WAVE < 858),
        "red": window & (near > 0.6) & (WAVE >= 858),
        "Ca": near < 0.35,
        "full": window,
    }
    cores = shifts()[1]
    print("Visit offsets relative to each series mean, km/s")
    print(
        f"  archive={v[epoch] - v.mean():.2f}  bright cores={cores[epoch] - cores.mean():.2f}"
    )
    for name, mask in domains.items():
        bank = normalized(
            CubicSpline(WAVE, signal, axis=1)(
                WAVE[None, mask] * (1 + GRID[:, None] / C)
            )
        )
        period, power, y, err, scales = self_test(t, groups, z, seed, bank)
        print(
            f"{name} offset={y[epoch]:.2f} peak={period:.7f} power={power:.4f} held-out RMS {rms(err[0]):.3f} -> {rms(err[1]):.3f} median scale={np.median(scales):.3f}"
        )
        # Two empirical baselines and two regressions using ONLY training core shifts.
        scores = np.empty((len(t), 4))
        for group in np.unique(groups):
            train = groups != group
            fast = cores - regress(t, cores, None, train, seed)[0]
            both = cores - regress(t, cores, z, train, seed)[0]
            for j, vel in enumerate([v, np.full(len(t), 14), fast, both]):
                scores[~train, j] = score_pixels(signal, train, vel, mask)
        print("  Flux SSE archive / constant / fast / both", scores.sum(0).round(4))
        print("  At largest-error visit", scores[epoch].round(4))
        assert y[epoch] > 25 and abs(period - seed) < 0.002
        assert scores[epoch, 3] < scores[epoch, 0]
        if name == "full":
            print("  Visits improved over archive", sum(scores[:, 3] < scores[:, 0]))
            print("  Removing two noisiest", scores[s < 3].sum(0).round(4))
            assert rms(err[1]) < rms(err[0]) and min(scales) > 0
    print(
        "PASS: four relative-shift estimates favor a larger redshift at the disputed visit."
    )


if __name__ == "__main__":
    main()
