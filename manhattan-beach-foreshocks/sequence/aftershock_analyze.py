"""Part A outcomes from the frozen aftershock tables (sequence/PLAN.md). numpy + scipy only.

python aftershock_analyze.py [aftershock_results.json]
"""
import csv, json, math, os, sys
from collections import Counter
import numpy as np
from scipy import optimize

HERE = os.path.dirname(os.path.abspath(__file__))
PARENT = os.path.dirname(HERE)
os.chdir(HERE)
sys.path.insert(0, PARENT)
import config as C            # parent: source volume definition
import config_seq as S
from analyze import ts, dist_km

DAY = 86400.0
T_MS = ts(S.MAINSHOCK_TIME)
A0, A1 = ts(S.WINDOW_A[0]), ts(S.WINDOW_A[1])


def in_volume(r):
    return (r["net"] == "ci" and dist_km(float(r["latitude"]), float(r["longitude"])) <= C.TEMPLATE_RADIUS_KM
            and C.TEMPLATE_DEPTH_KM[0] <= float(r["depth"]) <= C.TEMPLATE_DEPTH_KM[1])


def mc_maxc(m):
    cnt = Counter(np.round(np.array(m) * 10).astype(int))
    mode = max(cnt.items(), key=lambda kv: (kv[1], -kv[0]))[0]
    return round(mode / 10 + 0.2, 1)


def bvalue(m, mc):
    x = np.array([v for v in m if v >= mc])
    n = len(x)
    if n < 10:
        return {"n": n}
    b = math.log10(math.e) / (x.mean() - mc)
    sb = 2.30 * b * b * math.sqrt(((x - x.mean()) ** 2).sum() / (n * (n - 1)))
    return {"n": n, "b": b, "sigma_shi_bolt": sb}


def omori(times_d, t0, t1):
    t = np.array(times_d)
    n = len(t)
    if n < 10:
        return {"n": n}

    def I(c, p):
        """Integral of (t+c)^-p over [t0, t1], written with expm1 so it stays accurate near p = 1."""
        q = 1.0 - p
        a, b = math.log(t0 + c), math.log(t1 + c)
        return b - a if abs(q) < 1e-12 else (math.expm1(q * b) - math.expm1(q * a)) / q

    def nll_full(x):
        K, c, p = x
        if K <= 0 or c <= 0:
            return 1e30
        return -(n * math.log(K) - p * np.log(t + c).sum() - K * I(c, p))

    def nll_prof(y):
        c, p = math.exp(y[0]), y[1]
        K = n / I(c, p)
        return nll_full((K, c, p))
    best = None
    for lc in np.linspace(math.log(1e-5), math.log(5.0), 30):
        for p in np.linspace(0.3, 3.0, 28):
            v = nll_prof((lc, p))
            if best is None or v < best[0]:
                best = (v, lc, p)
    res = optimize.minimize(nll_prof, [best[1], best[2]], method="Nelder-Mead",
                            options={"xatol": 1e-8, "fatol": 1e-10, "maxiter": 4000})
    if not (math.log(1e-5) <= res.x[0] <= math.log(5.0) and 0.3 <= res.x[1] <= 3.0):
        res = optimize.minimize(nll_prof, [best[1], best[2]], method="L-BFGS-B",
                                bounds=[(math.log(1e-5), math.log(5.0)), (0.3, 3.0)])
    c, p = math.exp(res.x[0]), float(res.x[1])
    K = n / I(c, p)
    x0 = np.array([K, c, p])
    h = np.array([K * 1e-4, c * 1e-4, 1e-4])
    H = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            def f(di, dj):
                x = x0.copy(); x[i] += di * h[i]; x[j] += dj * h[j]
                return nll_full(x)
            H[i, j] = (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * h[i] * h[j])
    try:
        se = np.sqrt(np.diag(np.linalg.inv(H)))
    except np.linalg.LinAlgError:
        se = [float("nan")] * 3
    return {"n": n, "K": K, "c_days": c, "p": p, "se_K": float(se[0]), "se_c": float(se[1]), "se_p": float(se[2]),
            "neg_loglik": float(res.fun), "fit_interval_days": [t0, t1]}


def clipping():
    """Largest raw count in each window of the M >= 3.5 templates (needs the parent's raw template files)."""
    from obspy import read, UTCDateTime
    tm = json.load(open(os.path.join(PARENT, "data/templates.json")))["templates"]
    scale = {}
    for l in open("data/stations.txt"):
        if not l.startswith("#"):
            q = l.split("|")
            if q[2] == "" and q[13].upper() == "M/S":
                scale[(q[1], q[3])] = float(q[11])      # counts per m/s at the scale frequency
    clip = []
    for m in tm:
        if m["mag"] < 3.5:
            continue
        ref = UTCDateTime(m["ref_time"])
        worst, flat, vel = 0.0, 0, 0.0
        for ch in m["channels"]:
            f = os.path.join(PARENT, "cache/templates", f"{m['event_id']}.{ch['station']}.mseed")
            t = ref + ch["moveout_samples"] / 20.0
            for tr in read(f).select(channel=ch["channel"]):
                seg = np.abs(tr.slice(t, t + 3.0).data.astype(np.float64))
                if len(seg):
                    worst = max(worst, float(seg.max()))
                    flat = max(flat, int(np.sum(seg >= 0.999 * seg.max())))   # flat top: several samples at the peak
                    vel = max(vel, float(seg.max()) / scale[(ch["station"], ch["channel"])])
        clip.append({"event_id": m["event_id"], "mag": m["mag"], "max_abs_counts": worst, "flag": worst > S.CLIP_COUNTS,
                     "max_samples_within_0.1pct_of_peak": flat, "max_abs_velocity_m_s": vel})
    json.dump(clip, open("data/clipping.json", "w", newline="\n"), indent=1)
    print(clip)


def main(out="aftershock_results.json"):
    cat = [r for r in csv.DictReader(open("data/comcat_sequence.csv")) if in_volume(r)]
    catA = [r for r in cat if A0 <= ts(r["time"]) < A1]
    rows = list(csv.DictReader(open("data/as_detections.csv")))
    cands = list(csv.DictReader(open("data/as_candidates.csv")))
    get = lambda d, k: [r for r in rows if r["direction"] == d and float(r["k"]) == k]
    prim = get("forward", 9.0)
    detA = [r for r in prim if A0 <= ts(r["origin_time"]) < A1]
    revA = {str(k): sum(1 for r in get("reversed", k) if A0 <= ts(r["origin_time"]) < A1) for k in (8.0, 9.0, 12.0)}
    fwdA = {str(k): sum(1 for r in get("forward", k) if A0 <= ts(r["origin_time"]) < A1) for k in (8.0, 9.0, 12.0)}
    # leave-one-out recall
    fc = [(ts(c["origin_time"]), c["template_id"]) for c in cands if c["reversed"] == "0" and float(c["ratio"]) >= 9.0]
    fc.sort()
    tarr = np.array([t for t, _ in fc])
    rec = []
    for r in catA:
        t = ts(r["time"])
        lo, hi = np.searchsorted(tarr, t - C.ASSOCIATION_S), np.searchsorted(tarr, t + C.ASSOCIATION_S, side="right")
        others = {fc[i][1] for i in range(lo, hi)} - {r["id"]}
        rec.append({"event_id": r["id"], "mag": float(r["mag"]), "recovered": bool(others)})
    # time bins
    edges = [h * 3600.0 for h in S.TIME_BINS_H] + [A1 - T_MS]
    bins = []
    for a, b in zip(edges[:-1], edges[1:]):
        dm = [float(r["magnitude"]) for r in detA if a <= ts(r["origin_time"]) - T_MS < b and r["magnitude"] != ""]
        cm = [float(r["mag"]) for r in catA if a <= ts(r["time"]) - T_MS < b]
        c10 = sum(1 for r in csv.DictReader(open("data/comcat_sequence.csv")) if a <= ts(r["time"]) - T_MS < b)
        bins.append({"from_h": a / 3600, "to_h": b / 3600, "detections": len(dm), "catalogued": len(cm),
                     "catalogued_within_10km": c10,
                     "det_median_mag": float(np.median(dm)) if dm else None,
                     "cat_median_mag": float(np.median(cm)) if cm else None})
    dmag = [float(r["magnitude"]) for r in detA if r["magnitude"] != ""]
    cmag = [float(r["mag"]) for r in catA]
    mc_d, mc_c = mc_maxc(dmag), mc_maxc(cmag)
    t0, t1 = (A0 - T_MS) / DAY, (A1 - T_MS) / DAY
    om_d = omori([(ts(r["origin_time"]) - T_MS) / DAY for r in detA if r["magnitude"] != "" and float(r["magnitude"]) >= mc_d], t0, t1)
    om_c = omori([(ts(r["time"]) - T_MS) / DAY for r in catA if float(r["mag"]) >= mc_c], t0, t1)
    clip = json.load(open("data/clipping.json"))
    # not pre-registered: match every detection in A against the whole 10 km snapshot and a 150 km regional query
    allcat = [ts(r["time"]) for r in csv.DictReader(open("data/comcat_sequence.csv"))]
    reg = [ts(r["time"]) for r in csv.DictReader(open("data/comcat_regional_A.csv"))]
    vol_t = [ts(r["time"]) for r in catA]
    match = Counter()
    for r in detA:
        t = ts(r["origin_time"])
        if any(abs(t - u) <= C.ASSOCIATION_S for u in vol_t):
            match["volume_catalogue_2s"] += 1
        elif any(abs(t - u) <= C.ASSOCIATION_S for u in allcat):
            match["10km_snapshot_2s"] += 1
        elif any(abs(t - u) <= 5.0 for u in reg):
            match["regional_150km_5s"] += 1
        else:
            match["unmatched"] += 1
    unm = [float(r["magnitude"]) for r in detA if r["magnitude"] != ""
           and not any(abs(ts(r["origin_time"]) - u) <= 5.0 for u in allcat + reg)]

    def unmatched(rows):
        return [r for r in rows if not any(abs(ts(r["origin_time"]) - u) <= C.ASSOCIATION_S for u in allcat)
                and not any(abs(ts(r["origin_time"]) - u) <= 5.0 for u in reg)]
    unm_rows = unmatched(detA)
    big = [ts(r["time"]) for r in csv.DictReader(open("data/comcat_sequence.csv")) if float(r["mag"]) >= 2.5]
    coda = sum(1 for r in unm_rows if any(0 < ts(r["origin_time"]) - u <= 60.0 for u in big))
    det12 = [r for r in get("forward", 12.0) if A0 <= ts(r["origin_time"]) < A1]
    t6 = 6 * 3600.0 / DAY
    om6 = omori([(ts(r["origin_time"]) - T_MS) / DAY for r in detA if r["magnitude"] != "" and float(r["magnitude"]) >= mc_d
                 and (ts(r["origin_time"]) - T_MS) / DAY >= t6], t6, t1)
    res = {
        "window_A": S.WINDOW_A, "window_days": t1 - t0,
        "A1_counts": {"detections_by_threshold": fwdA, "time_reversed_by_threshold": revA,
                      "catalogued_in_volume": len(catA)},
        "A2_leave_one_out_recall": {"n": len(rec), "recovered": sum(r["recovered"] for r in rec),
                                    "missed": [r for r in rec if not r["recovered"]]},
        "A3_time_bins": bins,
        "A4_mc_b": {"detections": {"mc": mc_d, **bvalue(dmag, mc_d)}, "catalogue": {"mc": mc_c, **bvalue(cmag, mc_c)}},
        "A5_omori": {"detections_m_ge_mc": om_d, "catalogue_m_ge_mc": om_c},
        "A6_clipping": clip,
        "not_preregistered": {"unmatched_total": len(unm_rows),
                              "unmatched_within_60s_after_catalogued_M2.5": coda,
                              "unmatched_at_12xMAD": len(unmatched(det12)), "detections_at_12xMAD": len(det12),
                              "omori_detections_from_6h": om6,
                              "detection_catalogue_match": dict(match), "unmatched_by_mag":
                              {"lt_1.0": sum(1 for m in unm if m < 1.0), "1.0_to_1.5": sum(1 for m in unm if 1.0 <= m < 1.5),
                               "ge_1.5": sum(1 for m in unm if m >= 1.5)}},
    }
    json.dump(res, open(out, "w", newline="\n"), indent=1, default=float)
    print(json.dumps({k: res[k] for k in ("A1_counts", "A4_mc_b", "A5_omori")}, indent=1, default=float))
    print("recall", res["A2_leave_one_out_recall"]["recovered"], "/", res["A2_leave_one_out_recall"]["n"])
    print("bins", bins)
    print("clipping flags", [c for c in clip if c["flag"]])


if __name__ == "__main__":
    if sys.argv[1:2] == ["clipping"]:
        clipping()
    else:
        main(*sys.argv[1:])
