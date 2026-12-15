"""Independent transit-level reconstruction. Run from the folder containing data/."""

import csv
import hashlib
from pathlib import Path

import numpy as np
from astropy.io import fits
from astropy.timeseries import LombScargle
from scipy.optimize import least_squares

ROOT = Path("data")
IDS = ("3016443153610826240", "3016443153609702912")


def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def verify():
    for row in Path("data.sha256").read_text().splitlines():
        h, file = row.split("  ")
        if hashlib.sha256(Path(file).read_bytes()).hexdigest() != h:
            raise ValueError(file)


def eccentric(t, period, e, periastron):
    mean = 2 * np.pi * (t - periastron) / period
    E = mean.copy()
    for _ in range(14):
        E -= (E - e * np.sin(E) - mean) / (1 - e * np.cos(E))
    return E


def astrometry(tag):
    def parse(field):
        return np.fromstring(field[1:-1], sep=",")

    transits = []
    for row in read(ROOT / f"{tag}-ast.csv"):
        time = parse(row["obs_time_tcb"]) / 86400e9 - 2739.375
        rad = np.deg2rad(parse(row["scan_pos_angle"]))
        y = parse(row["centroid_pos_al"])
        err = parse(row["centroid_pos_error_al"])
        good = np.isfinite(y) & np.isfinite(rad) & (err > 0)
        good[0] = False
        if good.sum() < 3:
            continue
        t = np.mean(time[good])
        transits.append(
            [
                t,
                t + float(row["obs_time_bary_corr"]) / 86400e9,
                np.mean(np.sin(rad[good])),
                np.mean(np.cos(rad[good])),
                float(row["parallax_factor_al"]),
                np.median(y[good]),
            ]
        )
    return np.array(transits).T


def trial(data, params):
    t, tb, a, b, par, _y = data
    E = eccentric(tb, *params)
    x = np.cos(E) - params[1]
    v = np.sin(E) * np.sqrt(1 - params[1] ** 2)
    return np.column_stack(
        [a, b, a * t / 365.25, b * t / 365.25, par, a * x, b * x, a * v, b * v]
    )


def fit(data):
    def residual(params):
        design = trial(data, params)
        return data[-1] - design @ np.linalg.lstsq(design, data[-1], rcond=None)[0]

    periods = np.geomspace(60, 1800, 1800)
    start = min(periods, key=lambda p: np.linalg.norm(residual([p, 0, 0])))
    models = [
        least_squares(
            residual,
            [start, 0.3, start * f],
            bounds=([60, 0.001, -2000], [1800, 0.9, 2000]),
        )
        for f in np.arange(-0.5, 0.5, 0.125)
    ]
    best = min(models, key=lambda r: r.cost).x
    design = trial(data, best)
    coef = np.linalg.lstsq(design, data[-1], rcond=None)[0]
    return best, design, coef


def rv(tag):
    rows = read(ROOT / f"{tag}-rv.csv")
    return np.array(
        [
            [r[k] for k in ("obs_time_rv", "radial_velocity", "radial_velocity_error")]
            for r in rows
            if r["rv_validity_flag"] == "true"
        ],
        float,
    ).T


def scan(rvdata):
    t, v, err = rvdata
    model = LombScargle(t, v, err)
    freq, power = model.autopower(
        minimum_frequency=1 / 1500, maximum_frequency=2, samples_per_peak=25
    )
    i = np.argmax(power)
    return 1 / freq[i], power[i]


def project(result, t):
    # Deproject sky ellipse. Its line-of-sight component is ambiguous in sign.
    (P, e, tp), _D, k = result
    matrix = k[-4:].reshape(2, 2).T
    _, axes, V = np.linalg.svd(matrix)
    line = np.sqrt(axes[0] ** 2 - axes[1] ** 2) * V[1]
    E = eccentric(t, P, e, tp)
    conv = 4.74047 * 365.25 * 2 * np.pi / P / k[4]
    predicted = (
        conv
        * (-line[0] * np.sin(E) + line[1] * np.sqrt(1 - e * e) * np.cos(E))
        / (1 - e * np.cos(E))
    )
    K = np.linalg.norm(line) * conv / np.sqrt(1 - e * e)
    # Resolve the SVD sign convention only. The physical sign stays free.
    return predicted * np.sign(line[0]), K, axes


def amplitudes(data, result, tag, short):
    (P, e, _tp), D, k = result
    tv, vel, sigma = rv(tag)
    t = tv - 2739.375
    predicted, K, axes = project(result, t)
    slow = np.ones((len(t), 1))
    if tag == "B":
        slow = np.c_[slow, np.cos(2 * np.pi * t / short), np.sin(2 * np.pi * t / short)]
    print(
        f"{tag}  transits={len(data[-1])}  P={P:.4f} d  e={e:.4f}  parallax={k[4]:.4f} mas"
    )
    print(
        f"   photocentre={axes[0]:.4f} mas = {axes[0] / k[4]:.5f} au  implied K={K:.3f} km/s"
    )
    print(f"   position RMS={np.sqrt(np.mean((data[-1] - D @ k) ** 2)):.5f} mas")
    for mask in (
        [np.ones(len(t), bool), sigma < 3] if tag == "B" else [np.ones(len(t), bool)]
    ):
        X = np.column_stack([slow, predicted])[mask] / sigma[mask, None]
        y = vel[mask] / sigma[mask]
        beta = np.linalg.lstsq(X, y, rcond=None)[0]
        chi = [
            np.linalg.lstsq(X[:, :-1], y - w * X[:, -1], rcond=None)[1][0]
            for w in (0, 1, -1)
        ]
        print(
            f"   {len(y)} RVs  free outer scale |{abs(beta[-1]):.3f}|  "
            f"chi2 omitted={chi[0]:.2f}  best of +/-1={min(chi[1:]):.2f}"
        )
    if tag == "B":
        coeff = np.linalg.lstsq(slow / sigma[:, None], vel / sigma, rcond=None)[0]
        amp = np.linalg.norm(coeff[1:])
        print(f"   circular short period semi-amplitude={amp:.3f} km/s")
    return axes[0], D @ k


def check_short(data, result, short):
    # Conditional linear check only. The outer nonlinear elements use all transits.
    _, D, _k = result
    _, tb, a, b, _, y = data
    c = 2 * np.pi * tb / short
    X = np.c_[D, a * np.cos(c), a * np.sin(c), b * np.cos(c), b * np.sin(c)]

    def blocked(mat):
        days = np.floor(tb)
        res = np.empty_like(y)
        for day in np.unique(days):
            mask = days == day
            coeff = np.linalg.lstsq(mat[~mask], y[~mask], rcond=None)[0]
            res[mask] = y[mask] - mat[mask] @ coeff
        return np.sqrt(np.mean(res**2))

    print(
        f"   fixed-element day holdout RMS without/with inner={blocked(D):.5f}/{blocked(X):.5f}"
    )


def photometry():
    for file in sorted(ROOT.glob("tess*.fits")):
        with fits.open(file) as hd:
            z = hd[1].data
            t, x = z["TIME"], z["PDCSAP_FLUX"]
            m = np.isfinite(x) & (z["QUALITY"] == 0)
            t, x = t[m], x[m] / np.median(x[m])
            model = LombScargle(t, x)
            f, p = model.autopower(
                minimum_frequency=0.1, maximum_frequency=6, samples_per_peak=40
            )
            print(
                f"TESS sector {hd[0].header['SECTOR']}  n={len(x)}  strongest period={1 / f[np.argmax(p)]:.4f} d"
            )
    g = read(ROOT / "B-g.csv")
    t, y = np.array([[r["g_obs_time"], r["g_mag"]] for r in g if r["g_mag"]], float).T
    f, p = LombScargle(t, y).autopower(
        minimum_frequency=0.25, maximum_frequency=0.4, samples_per_peak=20
    )
    print(
        f"B Gaia G  n={len(t)}  strongest 2.5-4 day period={1 / f[np.argmax(p)]:.4f} d"
    )


def main():
    verify()
    vel = rv("B")
    short, power = scan(vel)
    leave = [scan(np.delete(vel, i, axis=1))[0] for i in range(len(vel[0]))]
    print(
        f"B velocity period={short:.7f} d  power={power:.5f}  "
        f"within 0.002 d after omitting one visit={sum(abs(t - short) < 0.002 for t in leave)}/{len(leave)}"
    )
    assert len(leave) == 24 and all(abs(t - short) < 0.002 for t in leave)
    params = []
    for tag in "AB":
        data = astrometry(tag)
        result = fit(data)
        params.append(result)
        amplitudes(data, result, tag, short)
        check_short(data, result, short)
    m = {r["source_id"]: r for r in read(ROOT / "wolf-mult.csv")}
    x, y = (m[i] for i in IDS)
    ra, dec = np.deg2rad(np.array([[r["ra"], r["dec"]] for r in (x, y)], float).T)
    u = (
        np.sin((dec[1] - dec[0]) / 2) ** 2
        + np.prod(np.cos(dec)) * np.sin((ra[1] - ra[0]) / 2) ** 2
    )
    sep = np.rad2deg(2 * np.arcsin(np.sqrt(u))) * 3600
    ca, cb = [r[2] for r in params]
    pi = (ca[4] + cb[4]) / 2
    dvy = np.linalg.norm(ca[2:4] - cb[2:4]) * 4.74047 / pi
    au = sep * 1000 / pi
    print(
        f"Pair: {sep:.4f} arcsec  {1000 / pi:.2f} pc  {au:.1f} projected au  {dvy:.3f} km/s transverse"
    )
    print(f"Projected minimum binding mass={dvy**2 * au / (2 * 29.785**2):.3f} solar")
    for file in ["wolf-nss.csv", "wolf-mult.csv"]:
        for r in read(ROOT / file):
            print(
                "Gaia table",
                r["source_id"],
                r["solution_type"],
                r["period"],
                "flags",
                r["flags"],
            )
    sky = {r["source_id"]: r for r in read(ROOT / "cone.csv")}
    (member,) = read(ROOT / "membership.csv")
    assert member["source_id"] == IDS[0]
    neighbor = member["related_sources"].strip("()")
    assert float(sky[neighbor]["parallax"]) < 1
    assert 253 < au < 254 and 2.39 < dvy < 2.41
    for s in [*IDS, neighbor]:
        row = sky[s]
        print(s, "parallax, pmRA*, pmDec", row["parallax"], row["pmra"], row["pmdec"])
    photometry()
    assert (
        385 < params[0][0][0] < 391
        and 540 < params[1][0][0] < 555
        and abs(short - 2.80761) < 0.001
    )
    print("PASS: three catalog periods recovered. Architecture remains a candidate.")


if __name__ == "__main__":
    main()
