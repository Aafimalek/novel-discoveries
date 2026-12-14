"""Independent check of the committed detections and results (numpy and the standard library only).

1. SHA-256 of every file listed in SHA256SUMS.txt.
2. Every primary detection (forward, 9 x MAD): recompute each channel's correlation from the stored
   template and data snippet, the network mean, the threshold test and the magnitude.
3. Re-run the cross-template association from data/candidates.csv for every threshold and subset.
4. Recompute counts, Poisson intervals, rate tests, the Omori-Utsu acceleration test, Mc, recall
   and self-detection with separate numerical code, and compare with results.json.
Usage: python verify_results.py [results.json]
"""
import csv, hashlib, json, math, sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
import numpy as np

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


def close(a, b, rel=1e-6, abs_=1e-9):
    if a is None or b is None:
        return a is b
    if isinstance(a, float) and math.isinf(a) or isinstance(b, float) and math.isinf(b):
        return a == b
    return abs(a - b) <= max(abs_, rel * max(abs(a), abs(b)))


def t_of(s):
    s = s.rstrip("Z")
    base, _, frac = s.partition(".")
    t = datetime.strptime(base, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp()
    return t + (float("0." + frac) if frac else 0.0)


# ---------------------------------------------------------------- special functions (own code)
def gamma_p(a, x):
    """Regularised lower incomplete gamma P(a, x)."""
    if x <= 0:
        return 0.0
    if x < a + 1:
        term = total = 1.0 / a
        ap = a
        for _ in range(10000):
            ap += 1
            term *= x / ap
            total += term
            if abs(term) < abs(total) * 1e-15:
                break
        return total * math.exp(-x + a * math.log(x) - math.lgamma(a))
    b, c, d = x + 1 - a, 1e300, 1 / (x + 1 - a)
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2
        d = an * d + b; d = 1e-300 if abs(d) < 1e-300 else d
        c = b + an / c; c = 1e-300 if abs(c) < 1e-300 else c
        d = 1 / d
        h *= d * c
        if abs(d * c - 1) < 1e-15:
            break
    return 1 - math.exp(-x + a * math.log(x) - math.lgamma(a)) * h


def beta_i(a, b, x):
    """Regularised incomplete beta I_x(a, b) by continued fraction."""
    if x <= 0:
        return 0.0
    if x >= 1:
        return 1.0
    lbt = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1 - x)
    if x > (a + 1) / (a + b + 2):
        return 1 - beta_i(b, a, 1 - x)
    qab, qap, qam = a + b, a + 1, a - 1
    c, d = 1.0, 1 - qab * x / qap
    d = 1 / (d if abs(d) > 1e-300 else 1e-300)
    h = d
    for m in range(1, 10000):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1 + aa * d; d = 1 / (d if abs(d) > 1e-300 else 1e-300)
        c = 1 + aa / c; c = c if abs(c) > 1e-300 else 1e-300
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1 + aa * d; d = 1 / (d if abs(d) > 1e-300 else 1e-300)
        c = 1 + aa / c; c = c if abs(c) > 1e-300 else 1e-300
        de = d * c
        h *= de
        if abs(de - 1) < 1e-15:
            break
    return math.exp(lbt) * h / a


def invert(f, target, lo, hi):
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def poisson_ci(n):
    lo = 0.0 if n == 0 else invert(lambda x: gamma_p(n, x), 0.025, 0, 10 * n + 50)
    hi = invert(lambda x: gamma_p(n + 1, x), 0.975, 0, 10 * n + 50)
    return lo, hi


def binom_sf_ge(k, n, p):
    return sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(max(k, 0), n + 1))


def poisson_sf_ge(k, mu):
    if k <= 0:
        return 1.0
    return 1 - sum(math.exp(-mu + i * math.log(mu) - math.lgamma(i + 1)) for i in range(k))


# ---------------------------------------------------------------- 1. hashes
def check_hashes():
    try:
        lines = open("SHA256SUMS.txt").read().split("\n")
    except FileNotFoundError:
        check(False, "SHA256SUMS.txt missing"); return
    n = 0
    for line in lines:
        if not line.strip():
            continue
        h, name = line.split(None, 1)
        name = name.lstrip("*")
        got = hashlib.sha256(open(name, "rb").read()).hexdigest()
        check(got == h, f"hash mismatch {name}")
        n += 1
    print(f"[1] {n} file hashes checked")


# ---------------------------------------------------------------- 2. snippets
def check_snippets(rows, tmeta, mad_k=9.0):
    tz = np.load("data/templates.npz")
    sz = np.load("data/snippets.npz")
    idx = {m["event_id"]: i for i, m in enumerate(tmeta)}
    n = 0
    for r in rows:
        if not r["snippet"]:
            continue
        j = idx[r["template_id"]]
        T = tz[f"t{j}"].astype(np.float64)
        if r["direction"] == "reversed":
            T = T[:, ::-1]
        D = sz[r["snippet"]].astype(np.float64)
        ccs, rat = [], []
        for t, x in zip(T, D):
            if not np.all(np.isfinite(x)):
                ccs.append(np.nan); rat.append(np.nan); continue
            tm, xm = t - t.mean(), x - x.mean()
            ccs.append(float(tm @ xm / math.sqrt((tm @ tm) * (xm @ xm))))
            rat.append(float(x @ t / (t @ t)))
        ccs, rat = np.array(ccs), np.array(rat)
        nv = int(np.isfinite(ccs).sum())
        net = float(np.nanmean(ccs))
        check(nv == int(r["n_channels"]) and nv >= 8, f"channel count {r['origin_time']}")
        check(abs(net - float(r["netcc"])) < 2e-4, f"netcc {r['origin_time']} {net} vs {r['netcc']}")
        check(net >= mad_k * float(r["mad"]) - 2e-4, f"threshold {r['origin_time']}")
        use = np.isfinite(ccs) & (ccs >= 0.3) & (rat > 0)
        if use.any():
            mag = tmeta[j]["mag"] + float(np.median(np.log10(rat[use])))
            check(r["magnitude"] != "" and abs(mag - float(r["magnitude"])) < 2e-3, f"magnitude {r['origin_time']}")
        n += 1
    print(f"[2] {n} detections recomputed from snippets")


# ---------------------------------------------------------------- 3. association
def check_association(rows, cands, tmeta, windows):
    def in_win(t):
        return any(t_of(a) <= t < t_of(b) for a, b in windows.values())
    outside = {m["event_id"] for m in tmeta if not in_win(t_of(m["time"]))}
    n = 0
    for direction, rev in (("forward", "0"), ("reversed", "1")):
        pool = [c for c in cands if c["reversed"] == rev]
        for k in (8.0, 9.0, 12.0):
            for subset in ("all", "recall"):
                expect = sorted((r["origin_time"], r["template_id"]) for r in rows
                                if r["direction"] == direction and float(r["k"]) == k and r["subset"] == subset)
                if subset == "recall" and (rev == "1" or k != 9.0):
                    check(not expect, f"unexpected rows {direction} {k} {subset}"); continue
                sel = sorted((c for c in pool if float(c["ratio"]) >= k
                              and (subset == "all" or c["template_id"] in outside)),
                             key=lambda c: (t_of(c["origin_time"]), c["template_id"]))
                got, group = [], []
                for c in sel:
                    if group and t_of(c["origin_time"]) - t_of(group[-1]["origin_time"]) > 2.0:
                        got.append(max(group, key=lambda x: (float(x["netcc"]), x["template_id"]))); group = []
                    group.append(c)
                if group:
                    got.append(max(group, key=lambda x: (float(x["netcc"]), x["template_id"])))
                got = sorted((c["origin_time"], c["template_id"]) for c in got)
                check(got == expect, f"association {direction} k={k} {subset}: {len(got)} vs {len(expect)}")
                n += 1
    print(f"[3] {n} association tables reproduced")


# ---------------------------------------------------------------- 4. statistics
def omori_fit(t, t1):
    t = np.asarray(t)
    n = len(t)

    def integ(a, b, c, p):
        return math.log((b + c) / (a + c)) if abs(p - 1) < 1e-9 else ((b + c) ** (1 - p) - (a + c) ** (1 - p)) / (1 - p)

    def nll(lc, p):
        c = math.exp(lc)
        K = n / integ(0, t1, c, p)
        return -(n * math.log(K) - p * float(np.sum(np.log(t + c))) - n)

    lo_c, hi_c, lo_p, hi_p = math.log(1e-4), math.log(2.0), 0.3, 3.0
    best = None
    for lc in np.linspace(lo_c, hi_c, 61):
        for p in np.linspace(lo_p, hi_p, 61):
            v = nll(lc, p)
            if best is None or v < best[0]:
                best = (v, lc, p)
    dc, dp = (hi_c - lo_c) / 60, (hi_p - lo_p) / 60
    for _ in range(40):
        v0, lc0, p0 = best
        for lc in np.linspace(max(lo_c, lc0 - dc), min(hi_c, lc0 + dc), 9):
            for p in np.linspace(max(lo_p, p0 - dp), min(hi_p, p0 + dp), 9):
                v = nll(lc, p)
                if v < best[0]:
                    best = (v, lc, p)
        dc, dp = dc / 3, dp / 3
    v, lc, p = best
    c = math.exp(lc)
    K = n / integ(0, t1, c, p)
    return v, c, p, K, integ


def check_stats(res, rows, cands, tmeta, cfg):
    win = {k: (t_of(a), t_of(b)) for k, (a, b) in cfg["WINDOWS"].items()}
    dur = {k: (b - a) / 86400 for k, (a, b) in win.items()}
    t_ms, t_m32 = t_of(cfg["MAINSHOCK_TIME"]), t_of(cfg["M32_TIME"])

    def wof(t):
        return next((k for k, (a, b) in win.items() if a <= t < b), None)

    def outcomes_check(label, dets, block, mmin=None):
        sel = [d for d in dets if mmin is None or (d["magnitude"] != "" and float(d["magnitude"]) >= mmin)]
        cnt = Counter(wof(t_of(d["origin_time"])) for d in sel)
        for w in "BFC":
            n = cnt.get(w, 0)
            b = block["counts"][w]
            check(b["n"] == n, f"{label} count {w}: {b['n']} vs {n}")
            lo, hi = poisson_ci(n)
            check(close(b["rate_ci95"][0], lo / dur[w], 1e-5) and close(b["rate_ci95"][1], hi / dur[w], 1e-5),
                  f"{label} Poisson CI {w}")
        for key, (w1, w2) in {"F_vs_C": ("F", "C"), "F_vs_B": ("F", "B")}.items():
            n1, n2 = cnt.get(w1, 0), cnt.get(w2, 0)
            pi0 = dur[w1] / (dur[w1] + dur[w2])
            p1 = binom_sf_ge(n1, n1 + n2, pi0) if n1 + n2 else 1.0
            e = block["excess"][key]
            check(e["n1"] == n1 and e["n2"] == n2 and close(e["p_one_sided"], p1, 1e-6, 1e-12),
                  f"{label} rate test {key}: {e['p_one_sided']} vs {p1}")
            if n1 > 0 and n2 > 0:
                lo = invert(lambda x: beta_i(n1, n2 + 1, x), 0.025, 0, 1)
                hi = invert(lambda x: beta_i(n1 + 1, n2, x), 0.975, 0, 1)
                conv = lambda q: q / (1 - q) * dur[w2] / dur[w1]
                check(close(e["rate_ratio_ci95"][0], conv(lo), 1e-4) and close(e["rate_ratio_ci95"][1], conv(hi), 1e-4),
                      f"{label} rate-ratio CI {key}")
        times = [(t_of(d["origin_time"]) - t_m32) / 86400 for d in sel
                 if wof(t_of(d["origin_time"])) == "F" and t_of(d["origin_time"]) - t_m32 > 1.0]
        t2 = (t_ms - t_m32) / 86400
        t1 = t2 - 1
        a = block["acceleration_test"]
        fit = [t for t in times if 0 < t <= t1]
        obs = sum(1 for t in times if t1 < t <= t2)
        check(a["n_fit"] == len(fit) and a["n_observed_final_24h"] == obs, f"{label} Omori counts")
        if len(fit) >= 3:
            v, c, p, K, integ = omori_fit(fit, t1)
            check(v <= a["neg_loglik"] + 1e-3, f"{label} Omori optimum: own {v} vs {a['neg_loglik']}")
            pred_own = K * integ(t1, t2, c, p)
            check(close(pred_own, a["predicted_final_24h"], 0.05, 0.05),
                  f"{label} Omori prediction {pred_own} vs {a['predicted_final_24h']}")
            pv = poisson_sf_ge(obs, a["predicted_final_24h"])
            check(close(pv, a["poisson_p_at_least_observed"], 1e-6, 1e-9), f"{label} Poisson tail")

    def get(direction, k, subset="all"):
        return [r for r in rows if r["direction"] == direction and float(r["k"]) == k and r["subset"] == subset]

    prim = get("forward", 9.0)
    outcomes_check("primary", prim, res["primary_k9"])
    mags = [float(d["magnitude"]) for d in prim if d["magnitude"] != "" and wof(t_of(d["origin_time"]))]
    cnt = Counter(int(round(m * 10)) for m in mags)
    mode = max(cnt.items(), key=lambda kv: (kv[1], -kv[0]))[0]
    mc = round(mode / 10 + 0.2, 1)
    check(close(mc, res["mc_max_curvature_plus_0.2"]), f"Mc {mc} vs {res['mc_max_curvature_plus_0.2']}")
    outcomes_check("primary M>=Mc", prim, res["primary_k9_m_ge_mc"], mc)
    outcomes_check("k8", get("forward", 8.0), res["robustness_k8"])
    outcomes_check("k12", get("forward", 12.0), res["robustness_k12"])
    for k in ("8.0", "9.0", "12.0"):
        for w in "BFC":
            n = sum(1 for d in get("reversed", float(k)) if wof(t_of(d["origin_time"])) == w)
            check(res["false_alarm_reversed_counts"][k][w] == n, f"reversed count {k} {w}")
    rec = [t_of(d["origin_time"]) for d in get("forward", 9.0, "recall")]
    for e in res["recall_outside_window_templates"]["events"]:
        ok = any(abs(t - t_of(e["time"])) <= 2.0 for t in rec)
        check(ok == e["recovered"], f"recall {e['event_id']}")
    extra = res["not_preregistered"]
    dst_end = t_of("2026-11-01T09:00:00")
    hours = Counter((int(d["origin_time"][11:13]) - (7 if t_of(d["origin_time"]) < dst_end else 8)) % 24
                    for d in prim if wof(t_of(d["origin_time"])))
    check(all(extra["local_hour_counts_primary_BFC"][str(h)] == hours.get(h, 0) for h in range(24)),
          "local-hour counts")
    if "exploratory_injection" in extra:
        inj = json.load(open("data/injection.json"))
        for key, col in (("median_m50", "m50"), ("median_m90", "m90")):
            vals = sorted(t[col] for t in inj["templates"] if t[col] is not None)
            n = len(vals)
            med = vals[n // 2] if n % 2 else (vals[n // 2 - 1] + vals[n // 2]) / 2
            check(abs(med - inj["summary"][key]) < 1e-3, f"injection {key}")
        for t in inj["templates"]:
            levels = sorted((t["mag"] + float(dm), f) for dm, f in t["curve_by_offset"].items())
            for col, lev in (("m50", 0.5), ("m90", 0.9)):
                first = next((m for m, f in levels if f >= lev), None)
                check(first is None and t[col] is None or first is not None and t[col] is not None
                      and abs(first - t[col]) < 1e-6, f"injection {col} {t['event_id']}")
    print(f"[4] statistics recomputed; Mc = {mc}")


def main(path="results.json"):
    cfg = {}
    exec(open("config.py").read(), cfg)
    res = json.load(open(path))
    rows = list(csv.DictReader(open("data/detections.csv")))
    cands = list(csv.DictReader(open("data/candidates.csv")))
    tmeta = json.load(open("data/templates.json"))["templates"]
    check_hashes()
    check_snippets([r for r in rows if r["snippet"]], tmeta)
    check_association(rows, cands, tmeta, cfg["WINDOWS"])
    check_stats(res, rows, cands, tmeta, cfg)
    if FAIL:
        print(f"VERIFICATION FAILED: {len(FAIL)} problem(s)")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(*sys.argv[1:])
