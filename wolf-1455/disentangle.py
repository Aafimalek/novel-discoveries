"""Orbit-conditioned spectral separation of Wolf 1455. Velocities in km/s."""

import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize
from scipy.signal.windows import tukey

from check import astrometry, fit, project, rv, scan, verify
from spectra import CA, EPOCH, WAVE, C, flux, highpass, regress, shifts

W = np.geomspace(WAVE[0], WAVE[-1], len(WAVE))
DVD = C * np.log(W[1] / W[0])
F = -2j * np.pi * np.fft.rfftfreq(len(W), DVD)[1:281]


def prepare(tag, nonca=False, half=0):
    sig = CubicSpline(WAVE, highpass(flux(tag), 6), axis=1)(W)
    w = tukey(len(W), 0.13)
    if nonca:
        near = np.min(abs(W[:, None] - CA), axis=1)
        w *= np.clip((near - 0.55) / 0.3, 0, 1)
    if half:
        w *= np.clip(0.5 + half * (W - 858) / 0.5, 0, 1)
    return np.fft.rfft(sig * w, axis=1, norm="ortho")[:, 1 : len(F) + 1]


def orbit(tag):
    t = rv(tag)[0] - EPOCH
    z, K, _axes = project(fit(astrometry(tag)), t)
    x = z / K
    if tag == "A":
        return t, -x, None
    y = shifts()[1]
    r, c, _p = regress(t, y, z, np.ones(len(t), bool), scan(rv(tag))[0])
    return t, x, (y - r - c[0] - c[-1] * z) / np.linalg.norm(c[1:3])


def solve(Y, v, train, ridge=0.5):
    D = np.exp(np.array(v)[:, :, None] * F)
    a = D[:, train].transpose(2, 1, 0)
    b = a.conj().transpose(0, 2, 1)
    g = b @ a + ridge * np.eye(len(v))
    h = b @ Y[train].T[:, :, None]
    S = np.linalg.solve(g, h)[:, :, 0].T
    pred = (D * S[:, None, :]).sum(0)
    return S, pred


def groups(t):
    return np.cumsum(np.r_[0, np.diff(t) > 1])


def matrix(x, u, model):
    # design[component,visit,amplitude] gives velocities by linear combination
    if u is None:
        a = np.zeros((len(model), len(x), len(model)))
        a[0, :, 0] = x
        if len(model) > 1 and model[1] == "2":
            a[1, :, 1] = -x
        return a
    a = np.zeros((len(model), len(x), 4))
    a[0, :, 0] = u
    a[0, :, 1] = x
    for i, role in enumerate(model[1:], 1):
        if role == "o":
            a[i, :, 2] = -x
        if role == "i":
            a[i, :, 1] = x
            a[i, :, 3] = -u
    return a


def limits(a):
    n = a.shape[-1]
    if n < 4:
        return [6.0] if n == 1 else [15.0, 18.0], [(0, 28), (0, 42)][:n]
    return [31.0, 5.0, 14.0, 54.0], [(15, 55), (-15, 18), (-15, 40), (20, 160)]


def fourier(Y, a, train, ridge=0.5):
    start, bounds = limits(a)

    def obj(k):
        v = a @ k
        S, p = solve(Y, v, train, ridge)
        res = p[train] - Y[train]
        loss = np.linalg.norm(res) ** 2 + ridge * np.linalg.norm(S) ** 2
        dv = np.exp(v[:, train, None] * F) * S[:, None, :] * F
        grad = 2 * np.einsum("ctk,ctf,tf->k", a[:, train], dv, res.conj()).real
        return loss, grad

    opt = minimize(
        obj, start, jac=True, bounds=bounds, method="L-BFGS-B", options={"ftol": 1e-10}
    )
    assert opt.success
    S, p = solve(Y, a @ opt.x, train, ridge)
    return opt.x, S, p


def fixed(Y, T, a, train):
    # Adopt the same reference absorption pattern, with free nonnegative depths.
    k0, limits0 = limits(a)
    n = len(a)

    def model(p):
        return np.exp(((a @ p[: len(k0)]) + p[-n - 1])[:, :, None] * F) * T

    def obj(p):
        D = model(p)[:, train]
        amp = p[-n:]
        R = (D * amp[:, None, None]).sum(0) - Y[train]
        g = (D * R.conj()).sum(1).real.sum(1)
        dv = (D * F * amp[:, None, None] * R.conj()).real.sum(2)
        return np.linalg.norm(R) ** 2, 2 * np.r_[
            np.einsum("ctk,ct->k", a[:, train], dv), dv.sum(), g
        ]

    init = np.r_[k0, 0, np.ones(n) / n]
    scale = np.r_[np.full(len(k0) + 1, 25.0), np.ones(n)]

    def fn(q):
        val, g = obj(q * scale)
        return val, g * scale

    b = np.array(limits0 + [(-10, 10)] + [(0, 2)] * n) / scale[:, None]
    opt = minimize(
        fn, init / scale, jac=True, bounds=b, method="L-BFGS-B", options={"ftol": 1e-11}
    )
    assert opt.success
    p = opt.x * scale
    return p, T, (model(p) * p[-n:, None, None]).sum(0)


def shared(Y, x, train, kind="pair", ridge=0.5):
    # One common normalized line spectrum and a free line contrast ratio.
    def design(p):
        if kind == "pair":
            return (1 - p[2]) * np.exp(p[0] * x[:, None] * F) + p[2] * np.exp(
                -p[1] * x[:, None] * F
            )
        if kind == "width":
            return np.exp(p[0] * x[:, None] * F + 0.5 * (p[1] * x[:, None] * F) ** 2)
        if kind == "static":
            return (1 - p[2]) * np.exp(p[0] * x[:, None] * F) + p[2]
        return np.exp(p[0] * x[:, None] * F)

    def model(p):
        D = design(p)
        S = (D[train].conj() * Y[train]).sum(0) / ((abs(D[train]) ** 2).sum(0) + ridge)
        return S, D * S

    def obj(p):
        S, pred = model(p)
        return np.linalg.norm((Y - pred)[train]) ** 2 + ridge * np.linalg.norm(S) ** 2

    b = [(0, 30), (0, 45), (0.01, 0.80)]
    k = {"pair": 3, "width": 2, "static": 3, "one": 1}[kind]
    opt = minimize(
        obj,
        [15.0, 18.0, 0.4][:k],
        bounds=b[:k],
        method="L-BFGS-B",
        options={"ftol": 1e-11},
    )
    assert opt.success
    return opt.x, *model(opt.x)


def predict(tag, t, x, u, Y, T, mode):
    g = groups(t)
    use = g >= 0
    if tag == "A":
        models = (
            ["one", "pair"] if mode == "free" else ["one", "static", "width", "pair"]
        )
    else:
        models = ["p", "poi"] if mode == "free" else ["p", "po", "pi", "psi", "poi"]
    losses = []
    folds = []
    for m in models:

        def estimate(keep, m=m):
            if tag == "A" and mode == "shared":
                return shared(Y, x, keep, m)
            a = matrix(x, u, ("12" if m == "pair" else "1") if tag == "A" else m)
            if mode == "free":
                return fourier(Y, a, keep)
            return fixed(Y, T, a, keep)

        k, S, _pred = estimate(use)
        err = []
        pars = []
        for j in np.unique(g):
            keep = g != j
            par, _, p = estimate(keep)
            err.append(np.linalg.norm((Y - p)[~keep]) ** 2)
            pars.append(par)
        losses.append(np.array(err))
        folds.append(np.array(pars))
        print(tag, mode, m, "CV", round(sum(err), 5), "fit", k.round(3))
    for m, l in zip(models[:-1], losses[:-1], strict=True):
        print(
            "  vs",
            m,
            "wins",
            sum(losses[-1] < l),
            "of",
            len(l),
            "gain %",
            round(100 * (1 - losses[-1].sum() / l.sum()), 3),
        )
    print("  omission range", folds[-1].min(0).round(3), folds[-1].max(0).round(3))
    if mode == "shared":
        assert losses[-1].sum() < losses[0].sum()
    return k, S, folds[-1], np.array(losses).T


def controls(Y, T, t, x, u, seed):
    # Conditional matched-filter checks with nuisance tracks fixed at their reduced fits.
    # Search across amplitudes in each permutation. No formal false-alarm calibration.
    rng = np.random.default_rng(seed)
    g = groups(t)
    for model in ["pi", "po"]:
        co, _, p = fixed(Y, T, matrix(x, u, model), g >= 0)
        R = Y - p
        inner = model == "po"
        base = co[4] + (co[1] * x if inner else 0 * x)
        shape = u if inner else x
        grid = np.arange(20, 161, 2) if inner else np.arange(0, 41)
        # Build cross-products at every visit and every reassigned phase.
        D = np.exp(-grid[:, None, None] * shape[None, :, None] * F) * T
        residual = R * np.exp(-base[:, None] * F)
        table = (D @ residual.conj().T).real

        def peak(idx, table=table):
            return table[:, idx, np.arange(len(t))].sum(1)

        score = peak(np.arange(len(t)))
        # Here each group of the same size exchanges its complete phase vector.
        blocks = [np.where(g == j)[0] for j in np.unique(g)]
        bins = [
            np.array([b for b in blocks if len(b) == s])
            for s in sorted({len(b) for b in blocks})
        ]
        null = []
        for _ in range(999):
            idx = np.arange(len(t))
            for b in bins:
                idx[b] = rng.permutation(b)
            null.append(peak(idx).max())
        print(
            "B residual search for",
            ("inner" if inner else "outer"),
            "K",
            grid[score.argmax()],
            "peak",
            round(score.max(), 4),
            "scrambles >= peak",
            sum(np.array(null) >= score.max()),
            "/999",
        )
        # Inject at fixed velocity into sign-randomized reduced residuals.
        # D is the same matched template, so this checks only idealized sensitivity.
        target = 60 if inner else 14
        signal = D[grid == target][0]
        kernel = (D * signal.conj()).real.sum((1, 2))
        noise = (
            rng.choice([-1, 1], size=(500, len(blocks)))[:, g]
            @ np.diagonal(table, axis1=1, axis2=2).T
        )
        for depth in [0.0, 0.05, 0.10, 0.15]:
            sim = noise + depth * kernel
            recovery = (np.abs(grid[sim.argmax(1)] - target) <= 5) & (
                sim.max(1) > np.quantile(noise.max(1), 0.95)
            )
            print("  injected line scale", depth, "recovered", recovery.sum(), "/500")


def write_csv(folder, name, data, cols):
    np.savetxt(
        folder / (name + ".csv"),
        data,
        fmt="%.8f",
        delimiter=",",
        header=cols,
        comments="",
    )


def main(folder):
    verify()
    ta, xa, _ = orbit("A")
    tb, xb, u = orbit("B")
    A = prepare("A", True)
    B = prepare("B", True)
    for tag, t, x, y, Y in [("A", ta, xa, None, A), ("B", tb, xb, u, B)]:
        k, S, _, _ = predict(tag, t, x, y, Y, None, "free")
        print(
            tag,
            "free-template real spectral correlations",
            np.corrcoef(S).real[0].round(3),
        )
        # Reconstruct the filtered contributions. The zero Fourier mode is absent.
        rest = np.fft.irfft(np.pad(S, ((0, 0), (1, 0))), n=len(W), norm="ortho")
        write_csv(
            folder,
            tag + "-separated",
            np.c_[W, rest.T],
            "nm,"
            + (
                "primary,secondary"
                if tag == "A"
                else "fast_primary,outer,fast_secondary"
            ),
        )
    ka, T, ja, la = predict("A", ta, xa, None, A, None, "shared")
    kb, _, jb, lb = predict("B", tb, xb, u, B, T, "fixed")
    write_csv(
        folder,
        "A-folds",
        np.c_[la, ja],
        "one,static,width,pair,K1,K2,secondary_line_share",
    )
    write_csv(
        folder,
        "B-folds",
        np.c_[lb, jb],
        "p,po,pi,psi,poi,Kfast,Kslow,Kouter,Kinner,offset,primary,outer,secondary",
    )
    write_csv(
        folder,
        "A-model",
        np.c_[ta, groups(ta), xa, xa * ka[0], -xa * ka[1]],
        "days,group,phase_shape,primary,secondary",
    )
    write_csv(
        folder,
        "B-model",
        np.c_[tb, groups(tb), xb, u, (matrix(xb, u, "poi") @ kb[:4]).T + kb[4]],
        "days,group,slow_shape,fast_shape,primary,outer,secondary",
    )
    controls(B, T, tb, xb, u, 1455)
    for label, mask, half in [("full", False, 0), ("blue", True, -1), ("red", True, 1)]:
        k, V, _ = shared(prepare("A", mask, half), xa, np.isfinite(ta))
        z, _, _ = fixed(
            prepare("B", mask, half), V, matrix(xb, u, "poi"), np.isfinite(tb)
        )
        print(label, "A", k.round(3), "B", z.round(3))
    print(
        "PASS: A shared pair improves held-out prediction. B tracks remain conditional."
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("."))
