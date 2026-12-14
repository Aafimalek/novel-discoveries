"""Pre-specified outcomes from the frozen detection tables (PLAN.md).

Reads data/*.csv and data/templates.json, writes results.json (or the path given).
Needs numpy and scipy only; no waveform access.
"""
import csv, json, math, sys
from collections import Counter
import numpy as np
from scipy import optimize, stats
import config as C

DAY = 86400.0


def ts(s):
    """ISO time (with or without trailing Z) to POSIX seconds."""
    from datetime import datetime, timezone
    s = s.rstrip("Z")
    if "." in s:
        head, frac = s.split(".")
        frac = (frac + "000000")[:6]
        s = f"{head}.{frac}"
        fmt = "%Y-%m-%dT%H:%M:%S.%f"
    else:
        fmt = "%Y-%m-%dT%H:%M:%S"
    return datetime.strptime(s, fmt).replace(tzinfo=timezone.utc).timestamp()


def dist_km(la, lo):
    return math.hypot((la - C.MAINSHOCK_LAT) * 111.195,
                      (lo - C.MAINSHOCK_LON) * 111.195 * math.cos(math.radians(C.MAINSHOCK_LAT)))


WIN = {k: (ts(a), ts(b)) for k, (a, b) in C.WINDOWS.items()}
DUR = {k: (b - a) / DAY for k, (a, b) in WIN.items()}
T_MS, T_M32 = ts(C.MAINSHOCK_TIME), ts(C.M32_TIME)


DST_END = ts("2026-11-01T09:00:00")   # Pacific daylight time (UTC-7) ends; standard time is UTC-8


def local_hour(iso):
    t = ts(iso)
    return (int(iso[11:13]) - (7 if t < DST_END else 8)) % 24


def window_of(t):
    for k, (a, b) in WIN.items():
        if a <= t < b:
            return k
    return None


def poisson_ci(n, alpha=0.05):
    lo = 0.0 if n == 0 else stats.chi2.ppf(alpha / 2, 2 * n) / 2
    hi = stats.chi2.ppf(1 - alpha / 2, 2 * n + 2) / 2
    return lo, hi


def rate_compare(n1, t1, n2, t2):
    """Exact conditional test of equal Poisson rates (one-sided: rate1 > rate2)."""
    n = n1 + n2
    pi0 = t1 / (t1 + t2)
    p_one = float(stats.binom.sf(n1 - 1, n, pi0)) if n else 1.0
    if n:
        lo = stats.beta.ppf(0.025, n1, n2 + 1) if n1 > 0 else 0.0
        hi = stats.beta.ppf(0.975, n1 + 1, n2) if n2 > 0 else 1.0
        conv = lambda p: (p / (1 - p)) * (t2 / t1) if p < 1 else math.inf
        rr = (n1 / t1) / (n2 / t2) if n2 else math.inf
        ci = (conv(lo), conv(hi))
    else:
        rr, ci = float("nan"), (float("nan"), float("nan"))
    return {"n1": n1, "n2": n2, "rate_ratio": rr, "rate_ratio_ci95": list(ci), "p_one_sided": p_one}


def omori_integral(a, b, c, p):
    if abs(p - 1) < 1e-9:
        return math.log((b + c) / (a + c))
    return ((b + c) ** (1 - p) - (a + c) ** (1 - p)) / (1 - p)


def omori_test(times_days, t1, t2):
    """Fit K/(t+c)^p on (0, t1]; predict and test the count in (t1, t2]."""
    fit_t = np.array([t for t in times_days if 0 < t <= t1])
    obs = int(sum(1 for t in times_days if t1 < t <= t2))
    n = len(fit_t)
    out = {"n_fit": n, "fit_interval_days": [0.0, t1], "test_interval_days": [t1, t2], "n_observed_final_24h": obs}
    if n < 3:
        out["note"] = "fewer than 3 events in the fit interval; test not performed"
        return out

    def nll(x):
        c, p = math.exp(x[0]), x[1]
        I = omori_integral(0, t1, c, p)
        K = n / I
        return -(n * math.log(K) - p * np.sum(np.log(fit_t + c)) - n)

    best = None
    for lc in np.linspace(math.log(1e-4), math.log(2.0), 25):
        for p in np.linspace(0.3, 3.0, 28):
            v = nll((lc, p))
            if best is None or v < best[0]:
                best = (v, lc, p)
    res = optimize.minimize(nll, [best[1], best[2]], method="L-BFGS-B",
                            bounds=[(math.log(1e-4), math.log(2.0)), (0.3, 3.0)])
    c, p = math.exp(res.x[0]), float(res.x[1])
    K = n / omori_integral(0, t1, c, p)
    pred = K * omori_integral(t1, t2, c, p)
    out.update({"c_days": c, "p": p, "K": K, "neg_loglik": float(res.fun),
                "predicted_final_24h": pred,
                "poisson_p_at_least_observed": float(stats.poisson.sf(obs - 1, pred)) if obs > 0 else 1.0})
    return out


def max_curvature_mc(mags):
    bins = np.round(np.array(mags) * 10).astype(int)
    cnt = Counter(bins)
    mode = max(cnt.items(), key=lambda kv: (kv[1], -kv[0]))[0]
    return round(mode / 10 + 0.2, 1)


def outcomes(dets, catalog_counts, mmin=None):
    sel = [d for d in dets if mmin is None or (d["magnitude"] != "" and float(d["magnitude"]) >= mmin)]
    counts = Counter(window_of(ts(d["origin_time"])) for d in sel)
    res = {"counts": {}, "excess": {}}
    for w in "BFC":
        n = counts.get(w, 0)
        lo, hi = poisson_ci(n)
        res["counts"][w] = {"n": n, "days": DUR[w], "rate_per_day": n / DUR[w],
                            "rate_ci95": [lo / DUR[w], hi / DUR[w]]}
        if catalog_counts is not None:
            res["counts"][w]["catalog_n"] = catalog_counts[w]
    res["excess"]["F_vs_C"] = rate_compare(counts.get("F", 0), DUR["F"], counts.get("C", 0), DUR["C"])
    res["excess"]["F_vs_B"] = rate_compare(counts.get("F", 0), DUR["F"], counts.get("B", 0), DUR["B"])
    times = [(ts(d["origin_time"]) - T_M32) / DAY for d in sel
             if window_of(ts(d["origin_time"])) == "F" and ts(d["origin_time"]) - T_M32 > 1.0]
    t2 = (T_MS - T_M32) / DAY
    res["acceleration_test"] = omori_test(times, t2 - 1.0, t2)
    return res


def main(out_path="results.json"):
    cat = list(csv.DictReader(open("data/comcat.csv")))
    vol = [r for r in cat if r["net"] == "ci"
           and dist_km(float(r["latitude"]), float(r["longitude"])) <= C.TEMPLATE_RADIUS_KM
           and C.TEMPLATE_DEPTH_KM[0] <= float(r["depth"]) <= C.TEMPLATE_DEPTH_KM[1]]
    cat_win = {w: [r for r in vol if window_of(ts(r["time"])) == w] for w in "BFC"}
    cat_counts = {w: len(v) for w, v in cat_win.items()}
    meta = json.load(open("data/templates.json"))
    tm = meta["templates"]
    rows = list(csv.DictReader(open("data/detections.csv")))
    cands = list(csv.DictReader(open("data/candidates.csv")))

    def get(direction, k, subset="all"):
        return [r for r in rows if r["direction"] == direction and float(r["k"]) == k and r["subset"] == subset]

    primary = get("forward", 9.0)
    mags = [float(d["magnitude"]) for d in primary if d["magnitude"] != "" and window_of(ts(d["origin_time"]))]
    mc = max_curvature_mc(mags) if mags else None

    # Recall: catalogued volume events in the windows, matched by detections from outside-window templates.
    rec_dets = [ts(d["origin_time"]) for d in get("forward", 9.0, "recall")]
    recall = []
    for r in sorted(vol, key=lambda r: r["time"]):
        w = window_of(ts(r["time"]))
        if w is None:
            continue
        dt = min((abs(t - ts(r["time"])) for t in rec_dets), default=math.inf)
        recall.append({"event_id": r["id"], "time": r["time"], "mag": float(r["mag"]), "window": w,
                       "recovered": dt <= C.ASSOCIATION_S, "nearest_s": dt if dt < math.inf else None})

    # Self-detection of templates whose own events were scanned.
    selfdet = []
    for m in tm:
        t = ts(m["time"])
        if m["time"][:10] not in C.SCAN_DAYS:
            continue
        best = max((float(c["netcc"]) for c in cands if c["template_id"] == m["event_id"] and c["reversed"] == "0"
                    and abs(ts(c["origin_time"]) - t) <= 1.0), default=None)
        selfdet.append({"event_id": m["event_id"], "time": m["time"], "netcc": best,
                        "pass": best is not None and best > 0.9})

    reversed_counts = {str(k): {w: sum(1 for d in get("reversed", k) if window_of(ts(d["origin_time"])) == w)
                                for w in "BFC"} for k in (8.0, 9.0, 12.0)}

    f_list = [{"origin_time": d["origin_time"], "magnitude": d["magnitude"], "netcc": float(d["netcc"]),
               "ratio_to_mad": float(d["ratio"]), "template_id": d["template_id"],
               "catalogued": any(abs(ts(d["origin_time"]) - ts(r["time"])) <= C.ASSOCIATION_S for r in vol)}
              for d in primary if window_of(ts(d["origin_time"])) == "F"]

    local_hours = Counter(local_hour(d["origin_time"]) for d in primary if window_of(ts(d["origin_time"])))
    extra = {"local_hour_counts_primary_BFC": {str(h): local_hours.get(h, 0) for h in range(24)}}
    try:
        hn = json.load(open("data/hourly_noise.json"))
        extra["diurnal_noise_summary"] = hn["summary"]
    except FileNotFoundError:
        pass
    try:
        extra["coverage"] = json.load(open("data/coverage.json"))
    except FileNotFoundError:
        pass
    try:
        inj = json.load(open("data/injection.json"))
        extra["exploratory_injection"] = {
            "summary": inj["summary"],
            "by_template": {t["event_id"]: {"mag": t["mag"], "m50": t["m50"], "m90": t["m90"]}
                            for t in inj["templates"]}}
    except FileNotFoundError:
        pass

    results = {
        "snapshot": "ComCat snapshot frozen 2026-12-13; 'uncatalogued' is relative to it",
        "templates": {"kept": len(tm), "rejected": {k: len(v) for k, v in meta["rejected"].items()}},
        "window_days": DUR,
        "catalog_counts_in_volume": cat_counts,
        "primary_k9": outcomes(primary, cat_counts),
        "mc_max_curvature_plus_0.2": mc,
        "primary_k9_m_ge_mc": outcomes(primary, cat_counts, mc) if mc is not None else None,
        "robustness_k8": outcomes(get("forward", 8.0), cat_counts),
        "robustness_k12": outcomes(get("forward", 12.0), cat_counts),
        "false_alarm_reversed_counts": reversed_counts,
        "recall_outside_window_templates": {
            "n": len(recall), "recovered": sum(r["recovered"] for r in recall), "events": recall},
        "self_detection": {"n": len(selfdet), "pass": sum(s["pass"] for s in selfdet), "events": selfdet},
        "foreshock_window_detections": sorted(f_list, key=lambda d: d["origin_time"]),
        "not_preregistered": extra,
    }
    json.dump(results, open(out_path, "w", newline="\n"), indent=1, default=float)
    p = results["primary_k9"]
    print("templates", len(tm), "| counts", {w: p["counts"][w]["n"] for w in "BFC"}, "| catalog", cat_counts)
    print("F vs C", p["excess"]["F_vs_C"]["p_one_sided"], "F vs B", p["excess"]["F_vs_B"]["p_one_sided"])
    print("acceleration", {k: p["acceleration_test"].get(k) for k in
                           ("n_fit", "p", "c_days", "predicted_final_24h", "n_observed_final_24h",
                            "poisson_p_at_least_observed")})
    print("Mc", mc, "| reversed", reversed_counts, "| recall", results["recall_outside_window_templates"]["recovered"],
          "/", len(recall), "| self", results["self_detection"]["pass"], "/", len(selfdet))


if __name__ == "__main__":
    main(*sys.argv[1:])
