"""Compare resolved spectral energy distributions against empirical dwarf composites."""

import numpy as np
from scipy.optimize import nnls

from check import IDS, ROOT, astrometry, fit, project, read, verify
from disentangle import F, fixed, groups, matrix, orbit, prepare, shared


def observed():
    a, b = (
        {r["source_id"]: r for r in read(ROOT / f"dr{n}-source.csv")} for n in [4, 3]
    )
    ir = {r["designation"]: r for r in read(ROOT / "fp_psc.csv")}
    obs = []
    for i, name in zip(IDS, ["05350949-0725306", "05350988-0725287"], strict=True):

        def gaia(row):
            return np.array(
                [float(row[f"phot_{x}_mean_mag"]) for x in ("bp", "g", "rp")]
            )

        j = ir[name]
        assert j["ph_qual"] == "AAA" and j["cc_flg"] == "ddd"
        par = float(a[i]["parallax"])
        y = np.r_[gaia(a[i]), [float(j[k + "_m"]) for k in "jhk"]] + 5 * np.log10(
            par / 100
        )
        print(
            i,
            "BP G RP J H Ks absolute",
            y.round(3),
            "DR3 minus DR4 optical",
            (gaia(b[i]) - gaia(a[i])).round(3),
        )
        obs.append(y)
    return np.array(obs)


def sequence():
    data = np.loadtxt(
        ROOT / "dwarfs.csv", delimiter=",", skiprows=1, usecols=range(1, 8)
    )[::-1]
    mass, color, g_rp, g, j, jh, k = data.T
    assert np.all(np.diff(mass) > 0)
    return mass, np.array([g - g_rp + color, g, g - g_rp, j, j - jh, k])


def mags(m):
    mass, seq = sequence()
    assert np.min(m) >= mass.min() and np.max(m) <= mass.max()
    return np.stack([np.interp(m, mass, b) for b in seq], axis=-1)


def combine(m):
    f = 10 ** (-0.4 * mags(m))
    return -2.5 * np.log10(f.sum(-2)), f[:, :, 1] / f[:, :, 1].sum(1)[:, None]


def photometry():
    obs = observed()
    _, seq = sequence()
    m = np.arange(0.08, 0.801, 0.005)
    u, v = np.tril_indices(len(m))
    pairs = np.stack([m[u], m[v]], axis=1)
    for i, y in enumerate(obs):
        print(
            "AB"[i],
            "single-sequence excess at BP-RP",
            round(
                np.interp(y[0] - y[2], (seq[0] - seq[2])[::-1], seq[1, ::-1]) - y[1], 3
            ),
        )
        for mult in [1, 2, 3]:
            if mult == 3 and i == 0:
                continue
            if mult == 3:
                a, b, c = np.where(
                    (m[:, None, None] >= m[None, :, None])
                    & (m[None, :, None] >= m[None, None, :])
                )
                grid = np.stack([m[a], m[b], m[c]], axis=1)
            else:
                grid = m[:, None] if mult == 1 else pairs
            pred, beta = combine(grid)
            for sl in [slice(None), slice(3), slice(3, None)]:
                loss = np.mean((pred[:, sl] - y[sl]) ** 2, 1) ** 0.5
                j = loss.argmin()
                print(
                    mult,
                    sl,
                    "RMS",
                    round(loss[j], 4),
                    "m",
                    grid[j].round(3),
                    "G shares",
                    beta[j].round(3),
                    "residual",
                    (pred[j] - y).round(3),
                )
    return obs


def sky(tag):
    result = fit(astrometry(tag))
    (p, _, _), _, k = result
    _, K, axes = project(result, np.array([0.0]))
    return p, K, axes[0] / k[4]


def joint(y, tag, ks, ratio):
    p, K, axis = sky(tag)
    c, d = ks
    m1, m2 = np.meshgrid(np.arange(0.35, 0.72, 0.002), np.arange(0.08, 0.72, 0.002))
    if tag == "A":
        keep = m2 <= m1
        grid = np.stack([m1[keep], m2[keep]], 1)
    else:
        grid = np.stack([m1.ravel(), ratio * m1.ravel(), m2.ravel()], 1)
    mag, beta = combine(grid)
    M = grid.sum(1)
    a = (M * (p / 365.25) ** 2) ** (1 / 3)
    frac = grid[:, -1] / M
    dyn = (axis * (c + d) / K) ** 3 / (p / 365.25) ** 2
    print(
        tag,
        "conditional spectroscopic total",
        round(dyn, 3),
        "solar, outer/secondary mass",
        round(dyn * c / (c + d), 3),
        "required G share",
        round((c - K) / (c + d), 3),
    )
    pred = (frac - beta[:, -1]) * a
    allowed = abs(pred / axis - 1) < 0.03
    # Positive photocenter displacement relative to the primary's orbit.
    loss = np.mean((mag - y) ** 2, 1) ** 0.5
    idx = np.where(allowed, loss, np.inf).argmin()
    assert allowed[idx]
    vel = K * a[idx] / axis * np.array([frac[idx], 1 - frac[idx]])
    print(
        tag,
        "photometry + sky masses",
        grid[idx].round(3),
        "G shares",
        beta[idx].round(3),
        "RMS",
        round(loss[idx], 4),
        "axis observed/fit",
        round(axis, 5),
        round(pred[idx], 5),
        "predicted K",
        vel.round(3),
    )
    return M[idx], vel


def binding(mass, offset):
    rows = {r["source_id"]: r for r in read(ROOT / "dr4-source.csv")}
    par, err, ra, dec, ma, md = np.array(
        [
            [float(rows[i][key]) for i in IDS]
            for key in ["parallax", "parallax_error", "ra", "dec", "pmra", "pmdec"]
        ]
    )
    r = (
        np.hypot(np.ptp(ra) * np.cos(np.deg2rad(dec.mean())), np.ptp(dec))
        * 3600000
        / par.mean()
    )
    vt = 4.74047 * np.hypot(np.ptp(ma), np.ptp(md)) / par.mean()
    depth = 206265000 * np.linalg.norm(err) / par.mean() ** 2
    print(
        "Catalog differential parallax and quadrature error (mas)",
        round(np.ptp(par), 4),
        round(np.linalg.norm(err), 4),
        "formal depth error au",
        round(depth),
    )
    print(
        "Catalog projected au, transverse km/s, template offset km/s",
        round(r, 2),
        round(vt, 3),
        round(offset, 3),
    )
    for delta in [0, offset, 3]:
        req = r * (vt**2 + delta**2) / (2 * 29.785**2)
        print("delta RV", round(delta, 3), "minimum binding mass", round(req, 3))
        for total in [1.5, mass, 2.5]:
            vesc2 = 2 * 29.785**2 * total / r
            rmax = 2 * 29.785**2 * total / (vt**2 + delta**2)
            print(
                "  solar",
                round(total, 3),
                "max RV at zero depth",
                round(np.sqrt(max(0, vesc2 - vt**2)), 3),
                "max depth au",
                round(np.sqrt(rmax**2 - r**2)) if rmax > r else "unbound",
            )


def compare_templates(Y, T, v, g, name):
    # Fixed tracks, training-only nonnegative depths. Same spectral reference and origin.
    D = np.exp(v[:, :, None] * F) * T
    X = np.stack([D.real, D.imag], -1).reshape(len(D), len(g), -1)
    R = np.stack([Y.real, Y.imag], -1).reshape(len(g), -1)
    losses = []
    for j in np.unique(g):
        a = nnls(X[:, g != j].reshape(len(D), -1).T, R[g != j].ravel())[0]
        losses.append(
            np.linalg.norm(R[g == j] - np.einsum("i,ijk->jk", a, X[:, g == j])) ** 2
        )
    print(name, "fixed-track loss", round(sum(losses), 5))
    return np.array(losses)


def main():
    verify()
    y = photometry()
    ta, xa, _ = orbit("A")
    tb, xb, u = orbit("B")
    A = prepare("A", True)
    B = prepare("B", True)
    ka, T, _ = shared(A, xa, np.isfinite(ta))
    kb, _, _ = fixed(B, T, matrix(xb, u, "poi"), np.isfinite(tb))
    ma, _va = joint(y[0], "A", ka[:2], None)
    mb, vb = joint(y[1], "B", kb[1:3], kb[0] / kb[3])
    binding(ma + mb, kb[4])
    g = groups(tb)
    # Conditional diagnostics at fixed shapes estimated from the complete samples.
    for s, k in [("unconstrained", kb[1:3]), ("photometric", vb)]:
        v = (
            np.array([kb[0] * u + k[0] * xb, -k[1] * xb, -kb[3] * u + k[0] * xb])
            + kb[4]
        )
        moving = compare_templates(B, T, v, g, s + " moving")
        v[1] = kb[4]
        static = compare_templates(B, T, v, g, s + " stationary")
        print("moving wins", sum(moving < static), "of", len(static))
    print("PASS: six-band fits and necessary binding conditions evaluated.")


if __name__ == "__main__":
    main()
