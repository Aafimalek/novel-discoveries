"""Independent optical checks and the two-component infrared match."""

import numpy as np
from astropy.io import fits
from astropy.timeseries import LombScargle

from check import ROOT, read, verify

P = 2.8078


def peak(label, t, v):
    ls = LombScargle(t, v)
    f, p = ls.autopower(minimum_frequency=0.1, maximum_frequency=4, samples_per_peak=50)
    j = p.argmax()
    print(
        f"{label} n={len(v)} peak={1 / f[j]:.5f} d power={p[j]:.4f} at {P} d={ls.power(1 / P):.4f}"
    )
    return 1 / f[j]


def ground():
    (source,) = read(ROOT / "ngts_id.csv")
    x = np.vstack(
        [
            np.genfromtxt(ROOT / f"ngts{i}.csv", delimiter=",", skip_header=1)
            for i in range(3)
        ]
    )
    t, v, _, flag = x[x[:, 0].argsort()].T
    assert len(t) == int(source["NPTS_TOTAL"]) and (flag == 0).sum() == int(
        source["NPTS"]
    )
    print(f"NGTS {len(t)} epochs, {sum(flag == 0)} unflagged, last HJD={t.max():.6f}")
    for cut in (False, True):
        good = (flag == 0) & np.isfinite(v)
        if cut:
            good &= abs(v - float(source["FLUX_MEAN"])) < 2000
        _, ix = np.unique(np.floor(t[good] * 48), return_inverse=True)
        time = np.bincount(ix, t[good]) / np.bincount(ix)
        flux = np.bincount(ix, v[good]) / np.bincount(ix)
        print(
            f"  clipped={cut} {good.sum()} points in {len(np.unique(np.floor(time)))} nights"
        )
        period = peak("NGTS", time, flux)
        if cut:
            assert 2.93 < period < 2.98
            for m in [time < 2457390, time >= 2457390]:
                peak("  partial", time[m], flux[m])
            # Descriptive folded profile, referenced to arbitrary HJD 2457300.
            phase = ((time - 2457300) / P) % 1
            bins = (phase * 32).astype(int)
            profile = np.array([np.median(flux[bins == i]) for i in range(32)])
            print(
                f"  folded bins min count={np.bincount(bins).min()} deepest median deficit={(1 - profile.min() / np.median(flux)) * 100:.3f}%"
            )
            assert np.all(np.isfinite(profile))


def pixel_shift(sector, period):
    with np.load(ROOT / f"moments{sector}.npz") as a:
        t = a["time"] - a["time"].mean()
        dx, dy = a["dx"], a["dy"]
        ab = a["ab"][1] - a["ab"][0]
        phase = 2 * np.pi * t / period
        design = np.column_stack(
            [
                np.cos(phase),
                np.sin(phase),
                np.ones_like(t),
                dx,
                dy,
                dx * dy,
                dx**2,
                dy**2,
                t,
                t**2,
                a["background"],
            ]
        )
        for n in [2, 3]:
            coeff = np.linalg.lstsq(design, a[f"mom{n}"], rcond=None)[0][:2]
            ref = a[f"ref{n}"]
            osc = coeff[:, 0] @ coeff
            delta = osc[1:] / osc[0] - ref[1:] / ref[0]
            along = delta @ ab / np.linalg.norm(ab)
            across = delta @ np.array([-ab[1], ab[0]]) / np.linalg.norm(ab)
            print(
                f"  {2 * n + 1}x{2 * n + 1} A-to-B separation={np.linalg.norm(ab):.3f} pixel, modulation offset along={along:.3f} across={across:.3f} pixel"
            )


def ztf(t, x):
    # HJD and TESS BTJD have different time standards. Use a 72 min window,
    # never these matches for precise phase or timing.
    for oid in ["356114400012566", "1401107300016051"]:
        rows = read(ROOT / (oid + ".csv"))
        pairs = []
        for r in rows:
            time = float(r["hjd"]) - 2457000
            m = abs(t - time) < 0.025
            if m.sum() >= 5 and r["catflags"] == "0":
                pairs.append([time, float(r["mag"]), np.median(x[m])])
        if len(pairs) < 3:
            print(f"  ZTF {oid} available overlaps={len(pairs)}")
            continue
        d = np.array(pairs)
        dates = np.floor(d[:, 0])
        obs = np.array([d[dates == day].mean(0) for day in np.unique(dates)])

        def corr(o):
            return np.corrcoef(o[:, 1:].T)[0, 1]

        leave = [corr(np.delete(obs, i, axis=0)) for i in range(len(obs))]
        print(
            f"  ZTF {oid} exposures={len(d)} nights={len(obs)} r={corr(obs):.3f} omit one night range={min(leave):.3f}..{max(leave):.3f}"
        )


def main():
    verify()
    ground()
    for f in sorted(ROOT.glob("tess*.fits")):
        with fits.open(f) as h:
            sector = h[0].header["SECTOR"]
            z = h[1].data
            m = (z["QUALITY"] == 0) & np.isfinite(z["PDCSAP_FLUX"] + z["TIME"])
            t, x = z["TIME"][m], z["PDCSAP_FLUX"][m].astype(float)
            period = peak(f"TESS {sector}", t, x)
            pixel_shift(sector, period)
            ztf(t, -2.5 * np.log10(x / np.median(x)))
    with fits.open(next(ROOT.glob("hlsp*.fits"))) as h:
        z = h[1].data
        for column in ["SAP_FLUX", "SYS_RM_FLUX", "DET_FLUX"]:
            m = (z["QUALITY"] == 0) & np.isfinite(z["TIME"] + z[column])
            period = peak("TESS 98 " + column, z["TIME"][m], z[column][m])
            if column != "DET_FLUX":
                assert 2.93 < period < 2.98
    pair = [r for r in read(ROOT / "fp_psc.csv") if r["ph_qual"] == "AAA"]
    assert len(pair) == 2
    ra, dec = np.array([[r["ra"], r["dec"]] for r in pair], float).T
    sep = 3600 * np.hypot(
        np.diff(ra)[0] * np.cos(np.deg2rad(dec.mean())), np.diff(dec)[0]
    )
    print(f"2MASS {pair[0]['xdate']} separation={sep:.3f} arcsec")
    for r in pair:
        print(r["designation"], "Ks", r["k_m"], "cc_flg", r["cc_flg"])
    print("PASS: ground and space photometry recover a roughly 2.95-day cycle.")


if __name__ == "__main__":
    main()
