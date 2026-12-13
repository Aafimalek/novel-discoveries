"""Detection threshold by injection (exploratory, added after the plan; see README).

For every template, scaled copies of the template are added to real noise at random times in
the quiet days of windows B and C. Each copy is placed at the template moveouts. The
network correlation is then computed as in the scan. An injection counts as detected when the
network correlation reaches 9 times the MAD of the same statistic at the same noise times
without injection. Magnitude follows the detector's own scale: M = M_template + log10(a).

This is a best case, because an injected event has exactly the template's waveform. Writes
data/injection.json.
"""
import csv, json, math
import numpy as np
import matched_filter as M
from analyze import ts

C = M.C
L, SR = M.L, M.SR
RNG = np.random.default_rng(20261213)
DAYS = [d for d in C.SCAN_DAYS if d <= "2026-11-22" and d >= "2026-11-16"] + \
       [d for d in C.SCAN_DAYS if "2026-10-05" <= d <= "2026-10-16"]
PER_DAY = 25
DMAG = np.round(np.arange(-3.0, 0.01, 0.1), 1)


def network_curve(X, TT):
    """Network correlation of noise alone, and of noise plus 10**dm times the template."""
    tm = TT - TT.mean(axis=1, keepdims=True)
    tn = np.sqrt((tm ** 2).sum(axis=1))

    def netcc(Y):
        ym = Y - Y.mean(axis=1, keepdims=True)
        return float(((tm * ym).sum(axis=1) / (tn * np.sqrt((ym ** 2).sum(axis=1)))).mean())
    return netcc(X), [netcc(X + (10.0 ** dm) * TT) for dm in DMAG]


def main():
    meta, temps = M.load_templates()
    busy = [ts(r["origin_time"]) for r in csv.DictReader(open("data/candidates.csv"))]
    busy += [ts(r["time"]) for r in csv.DictReader(open("data/comcat.csv"))]
    busy = np.sort(np.array(busy))
    net = {j: [] for j in range(len(meta))}        # per template: (noise netcc, injected netcc curve)
    for day in DAYS:
        t0 = ts(day + "T00:00:00")
        data = {}
        for sta in C.STATIONS:
            for cha, dv in M.load_day(sta, day).items():
                data[(sta, cha)] = dv
        for j, (m, T) in enumerate(zip(meta, temps)):
            span = M.DAY_N - 400
            got = 0
            while got < PER_DAY:
                p = int(RNG.integers(0, span))
                t = t0 + p / SR
                k = np.searchsorted(busy, t)
                if (k < len(busy) and busy[k] - t < 60) or (k > 0 and t - busy[k - 1] < 60):
                    continue
                X, TT = [], []
                for ci, ch in enumerate(m["channels"]):
                    dv = data.get((ch["station"], ch["channel"]))
                    i = p + ch["moveout_samples"]
                    if dv is None or not dv[1][i:i + L].all():
                        continue
                    X.append(dv[0][i:i + L].astype(np.float64)); TT.append(T[ci])
                if len(X) < C.MIN_CHANNELS_AT_DETECTION:
                    continue
                net[j].append(network_curve(np.array(X), np.array(TT)))
                got += 1
        print("injection noise sampled", day, flush=True)
    out = []
    for j, m in enumerate(meta):
        samples = net[j]
        base = np.array([b for b, _ in samples])
        curves = np.array([c for _, c in samples])
        mad = float(np.median(np.abs(base - np.median(base))))
        det = (curves >= C.MAD_MULTIPLIER * mad).mean(axis=0)

        def cross(level):
            idx = np.nonzero(det >= level)[0]
            return round(float(m["mag"] + DMAG[idx[0]]), 2) if len(idx) else None
        out.append({"event_id": m["event_id"], "mag": m["mag"], "n_noise": len(samples), "mad_noise": mad,
                    "m50": cross(0.5), "m90": cross(0.9),
                    "curve_by_offset": {f"{dm:+.1f}": float(f) for dm, f in zip(DMAG, det)}})
    m50 = [o["m50"] for o in out if o["m50"] is not None]
    m90 = [o["m90"] for o in out if o["m90"] is not None]
    summary = {"templates": len(out), "noise_days": DAYS, "per_day": PER_DAY, "seed": 20261213,
               "median_m50": round(float(np.median(m50)), 4), "median_m90": round(float(np.median(m90)), 4),
               "m90_quartiles": [round(float(np.percentile(m90, 25)), 4), round(float(np.percentile(m90, 75)), 4)],
               "m90_range": [min(m90), max(m90)]}
    json.dump({"summary": summary, "templates": out}, open("data/injection.json", "w", newline="\n"), indent=1)
    print(summary)


if __name__ == "__main__":
    main()
