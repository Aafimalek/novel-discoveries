"""Independent check of the aftershock scan and relocation (numpy and the standard library only).

A1  SHA-256 of every file in SHA256SUMS.txt.
A2  Every 9 x MAD aftershock detection: correlations, network mean, threshold, magnitude from snippets.
A3  Cross-template association for every threshold, from data/as_candidates.csv.
A4  Counts, leave-one-out recall, time bins, Mc, b-values, Omori-Utsu refit (own optimiser).
B1  400 cross-correlation measurements recomputed from stored waveform windows.
B2  Residuals of all committed differential times at catalogue and relocated hypocentres,
    with separately written layered travel times and great-circle distances.
B3  Plane fit of the relocated aftershocks (own SVD + bisquare), angles to the nodal planes,
    replicate agreement, synthetic recovery and the decision rule.
Usage: python verify_sequence.py
"""
import csv, gzip, hashlib, json, math, os, sys
from collections import Counter
from datetime import datetime, timezone
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
PARENT = os.path.dirname(HERE)
FAIL = []


def check(ok, msg):
    if not ok:
        FAIL.append(msg); print("FAIL:", msg)


def t_of(s):
    s = s.rstrip("Z")
    base, _, frac = s.partition(".")
    return datetime.strptime(base, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp() + (float("0." + frac) if frac else 0.0)


def cfg(path):
    d = {}
    exec(open(path).read(), d)
    return d


S = cfg("config_seq.py")
P = cfg(os.path.join(PARENT, "config.py"))


def opener(path):
    return gzip.open(path, "rt") if path.endswith(".gz") else open(path)


# ------------------------------------------------------------------ A1
def hashes():
    n = 0
    for line in open("SHA256SUMS.txt"):
        if line.strip():
            h, name = line.split(None, 1)
            check(hashlib.sha256(open(name.strip().lstrip("*"), "rb").read()).hexdigest() == h, f"hash {name.strip()}")
            n += 1
    print(f"[A1] {n} file hashes checked")


# ------------------------------------------------------------------ A2, A3
def snippets(rows, tmeta):
    tz = np.load(os.path.join(PARENT, "data/templates.npz"))
    sz = np.load("data/as_snippets.npz")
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
        cc, ra = [], []
        for t, x in zip(T, D):
            if not np.all(np.isfinite(x)):
                cc.append(np.nan); ra.append(np.nan); continue
            tm, xm = t - t.mean(), x - x.mean()
            cc.append(float(tm @ xm / math.sqrt((tm @ tm) * (xm @ xm)))); ra.append(float(x @ t / (t @ t)))
        cc, ra = np.array(cc), np.array(ra)
        net = float(np.nanmean(cc))
        check(abs(net - float(r["netcc"])) < 2e-4 and int(np.isfinite(cc).sum()) == int(r["n_channels"]) >= 8,
              f"netcc {r['origin_time']}")
        check(net >= 9.0 * float(r["mad"]) - 2e-4, f"threshold {r['origin_time']}")
        use = np.isfinite(cc) & (cc >= 0.3) & (ra > 0)
        if use.any():
            check(r["magnitude"] != "" and abs(tmeta[j]["mag"] + float(np.median(np.log10(ra[use]))) - float(r["magnitude"])) < 2e-3,
                  f"magnitude {r['origin_time']}")
        n += 1
    print(f"[A2] {n} aftershock detections recomputed from snippets")


def association(rows, cands):
    n = 0
    for d, rev in (("forward", "0"), ("reversed", "1")):
        for k in (8.0, 9.0, 12.0):
            exp = sorted((r["origin_time"], r["template_id"]) for r in rows if r["direction"] == d and float(r["k"]) == k)
            sel = sorted((c for c in cands if c["reversed"] == rev and float(c["ratio"]) >= k),
                         key=lambda c: (t_of(c["origin_time"]), c["template_id"]))
            got, g = [], []
            for c in sel:
                if g and t_of(c["origin_time"]) - t_of(g[-1]["origin_time"]) > 2.0:
                    got.append(max(g, key=lambda x: (float(x["netcc"]), x["template_id"]))); g = []
                g.append(c)
            if g:
                got.append(max(g, key=lambda x: (float(x["netcc"]), x["template_id"])))
            check(sorted((c["origin_time"], c["template_id"]) for c in got) == exp, f"association {d} {k}")
            n += 1
    print(f"[A3] {n} association tables reproduced")


# ------------------------------------------------------------------ A4
def a_stats(res, rows, cands):
    def dist(la, lo):
        return math.hypot((la - P["MAINSHOCK_LAT"]) * 111.195,
                          (lo - P["MAINSHOCK_LON"]) * 111.195 * math.cos(math.radians(P["MAINSHOCK_LAT"])))
    t_ms = t_of(S["MAINSHOCK_TIME"]); a0, a1 = t_of(S["WINDOW_A"][0]), t_of(S["WINDOW_A"][1])
    cat = [r for r in csv.DictReader(open("data/comcat_sequence.csv")) if r["net"] == "ci"
           and dist(float(r["latitude"]), float(r["longitude"])) <= P["TEMPLATE_RADIUS_KM"]
           and P["TEMPLATE_DEPTH_KM"][0] <= float(r["depth"]) <= P["TEMPLATE_DEPTH_KM"][1] and a0 <= t_of(r["time"]) < a1]
    check(res["A1_counts"]["catalogued_in_volume"] == len(cat), "catalogue count")
    for d, key in (("forward", "detections_by_threshold"), ("reversed", "time_reversed_by_threshold")):
        for k in ("8.0", "9.0", "12.0"):
            n = sum(1 for r in rows if r["direction"] == d and r["k"] == k and a0 <= t_of(r["origin_time"]) < a1)
            check(res["A1_counts"][key][k] == n, f"count {d} {k}")
    fc = [(t_of(c["origin_time"]), c["template_id"]) for c in cands if c["reversed"] == "0" and float(c["ratio"]) >= 9.0]
    rec = sum(1 for r in cat if any(abs(t - t_of(r["time"])) <= 2.0 and tid != r["id"] for t, tid in fc))
    check(res["A2_leave_one_out_recall"]["recovered"] == rec and res["A2_leave_one_out_recall"]["n"] == len(cat), "recall")
    det = [r for r in rows if r["direction"] == "forward" and r["k"] == "9.0" and a0 <= t_of(r["origin_time"]) < a1]
    edges = [h * 3600.0 for h in S["TIME_BINS_H"]] + [a1 - t_ms]
    for b, lo, hi in zip(res["A3_time_bins"], edges[:-1], edges[1:]):
        nd = sum(1 for r in det if lo <= t_of(r["origin_time"]) - t_ms < hi and r["magnitude"] != "")
        nc = sum(1 for r in cat if lo <= t_of(r["time"]) - t_ms < hi)
        check(b["detections"] == nd and b["catalogued"] == nc, f"time bin {lo}")

    def mc(m):
        cnt = Counter(int(round(x * 10)) for x in m)
        return round(max(cnt.items(), key=lambda kv: (kv[1], -kv[0]))[0] / 10 + 0.2, 1)
    dm = [float(r["magnitude"]) for r in det if r["magnitude"] != ""]
    cm = [float(r["mag"]) for r in cat]
    for name, m, block in (("detections", dm, res["A4_mc_b"]["detections"]), ("catalogue", cm, res["A4_mc_b"]["catalogue"])):
        c = mc(m)
        check(abs(c - block["mc"]) < 1e-9, f"Mc {name}")
        x = np.array([v for v in m if v >= c])
        if len(x) >= 10:
            b = math.log10(math.e) / (x.mean() - c)
            check(abs(b - block["b"]) < 1e-9, f"b {name}")
            sb = 2.30 * b * b * math.sqrt(((x - x.mean()) ** 2).sum() / (len(x) * (len(x) - 1)))
            check(abs(sb - block["sigma_shi_bolt"]) < 1e-9, f"sigma b {name}")
    t0, t1 = (a0 - t_ms) / 86400, (a1 - t_ms) / 86400
    for name, times, block in (
            ("detections", [(t_of(r["origin_time"]) - t_ms) / 86400 for r in det if r["magnitude"] != "" and float(r["magnitude"]) >= mc(dm)],
             res["A5_omori"]["detections_m_ge_mc"]),
            ("catalogue", [(t_of(r["time"]) - t_ms) / 86400 for r in cat if float(r["mag"]) >= mc(cm)], res["A5_omori"]["catalogue_m_ge_mc"])):
        t = np.array(times)
        check(block["n"] == len(t), f"Omori n {name}")
        if len(t) < 10:
            continue

        def I(c, p):
            # series in q = 1 - p near zero, closed form elsewhere
            q, a, b = 1.0 - p, math.log(t0 + c), math.log(t1 + c)
            if abs(q) < 1e-4:
                return (b - a) + q * (b * b - a * a) / 2 + q * q * (b ** 3 - a ** 3) / 6
            return (math.exp(q * b) - math.exp(q * a)) / q

        def nll(lc, p):
            c = math.exp(lc); K = len(t) / I(c, p)
            return -(len(t) * math.log(K) - p * float(np.log(t + c).sum()) - len(t))
        best = None
        lo_c, hi_c = math.log(1e-5), math.log(5.0)
        for lc in np.linspace(lo_c, hi_c, 61):
            for p in np.linspace(0.3, 3.0, 61):
                v = nll(lc, p)
                if best is None or v < best[0]:
                    best = (v, lc, p)
        dc, dp = (hi_c - lo_c) / 60, 2.7 / 60
        for _ in range(80):                      # shrinking local grids; the c-p ridge is flat, so shrink slowly
            v0, lc0, p0 = best
            for lc in np.linspace(max(lo_c, lc0 - dc), min(hi_c, lc0 + dc), 21):
                for p in np.linspace(max(0.3, p0 - dp), min(3.0, p0 + dp), 21):
                    v = nll(lc, p)
                    if v < best[0]:
                        best = (v, lc, p)
            if best[0] >= v0 - 1e-12:
                dc, dp = dc / 1.5, dp / 1.5
        check(best[0] <= block["neg_loglik"] + 1e-3 and abs(best[2] - block["p"]) < 0.02, f"Omori {name}: p {best[2]} vs {block['p']}")
    allcat = [t_of(r["time"]) for r in csv.DictReader(open("data/comcat_sequence.csv"))]
    reg = [t_of(r["time"]) for r in csv.DictReader(open("data/comcat_regional_A.csv"))]
    vol = [t_of(r["time"]) for r in cat]
    big = [t_of(r["time"]) for r in csv.DictReader(open("data/comcat_sequence.csv")) if float(r["mag"]) >= 2.5]
    cls = Counter()
    unmatched = []
    for r in det:
        t = t_of(r["origin_time"])
        if any(abs(t - u) <= 2.0 for u in vol):
            cls["volume_catalogue_2s"] += 1
        elif any(abs(t - u) <= 2.0 for u in allcat):
            cls["10km_snapshot_2s"] += 1
        elif any(abs(t - u) <= 5.0 for u in reg):
            cls["regional_150km_5s"] += 1
        else:
            cls["unmatched"] += 1; unmatched.append(t)
    npre = res["not_preregistered"]
    check(dict(cls) == npre["detection_catalogue_match"], f"match table {dict(cls)}")
    check(npre["unmatched_within_60s_after_catalogued_M2.5"] == sum(1 for t in unmatched if any(0 < t - u <= 60 for u in big)),
          "coda count")
    d12 = [r for r in rows if r["direction"] == "forward" and r["k"] == "12.0" and a0 <= t_of(r["origin_time"]) < a1]
    u12 = sum(1 for r in d12 if not any(abs(t_of(r["origin_time"]) - u) <= 2.0 for u in allcat)
              and not any(abs(t_of(r["origin_time"]) - u) <= 5.0 for u in reg))
    check(npre["unmatched_at_12xMAD"] == u12 and npre["detections_at_12xMAD"] == len(d12), "12 x MAD unmatched")
    print(f"[A4] aftershock statistics recomputed; unmatched {cls['unmatched']} (9 x MAD), {u12} (12 x MAD)")


# ------------------------------------------------------------------ B1
def cc_spot():
    meta = json.load(open("data/cc_spotcheck.json"))
    z = np.load("data/cc_spotcheck.npz")
    n = 0
    for m in meta:
        a, b, L = z[f"a{m['k']}"], z[f"b{m['k']}"], m["lag_n"]
        xa = a[L:len(a) - L]
        xa = xa - xa.mean(); na = math.sqrt(xa @ xa)
        c = []
        for l in range(-L, L + 1):
            seg = b[L + l:L + l + len(xa)]; seg = seg - seg.mean()
            c.append(float(xa @ seg / (na * math.sqrt(seg @ seg))))
        k = int(np.argmax(c))
        delta = 0.5 * (c[k - 1] - c[k + 1]) / (c[k - 1] - 2 * c[k] + c[k + 1])
        lag = ((k - L) + delta) / m["sr"]
        dt = (m["ta"] - m["ot1"]) - (m["tb"] + lag - m["ot2"])
        check(abs(c[k] - m["cc"]) < 1e-9 and abs(dt - m["dt"]) < 1e-6 and c[k] >= S["CC_MIN"], f"cc spot {m['k']}")
        n += 1
    print(f"[B1] {n} cross-correlation measurements recomputed")


# ------------------------------------------------------------------ B2
def travel_time(top, vel, z, x, elev):
    """First arrival over a flat layered model: direct ray (shooting) or head waves; elevation in km."""
    bounds = [0.0] + [t + elev for t in top[1:]] + [1e9]
    z = z + elev
    lay = next(i for i in range(len(top)) if bounds[i] <= z < bounds[i + 1])
    h = [bounds[i + 1] - bounds[i] for i in range(lay)] + [z - bounds[lay]]
    v = vel[:lay + 1]
    best = math.inf
    pmax = 1.0 / max(v)
    f = lambda p: sum(hi * p * vi / math.sqrt(1.0 - (p * vi) ** 2) for hi, vi in zip(h, v)) - x
    if x == 0:
        best = sum(hi / vi for hi, vi in zip(h, v))
    elif f(pmax * (1 - 1e-12)) >= 0:
        a, b = 0.0, pmax * (1 - 1e-12)
        for _ in range(100):
            m = (a + b) / 2
            a, b = (m, b) if f(m) < 0 else (a, m)
        p = (a + b) / 2
        best = sum(hi / (vi * math.sqrt(1.0 - (p * vi) ** 2)) for hi, vi in zip(h, v))
    for r in range(lay + 1, len(vel)):
        vr = vel[r]
        if vr <= max(vel[:r]):
            continue
        segs = [(bounds[lay + 1] - z, vel[lay])] + [(bounds[i + 1] - bounds[i], vel[i]) for i in range(lay + 1, r)]
        segs += [(bounds[i + 1] - bounds[i], vel[i]) for i in range(r)]
        q = [vi / vr for _, vi in segs]
        if sum(hi * qi / math.sqrt(1 - qi * qi) for (hi, _), qi in zip(segs, q)) > x:
            continue
        best = min(best, x / vr + sum(hi * math.sqrt(1.0 / vi ** 2 - 1.0 / vr ** 2) for hi, vi in segs))
    return best


def great_circle_km(la1, lo1, la2, lo2):
    p1, p2 = math.radians(la1), math.radians(la2)
    dp, dl = p2 - p1, math.radians(lo2 - lo1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * 6371.0 * math.asin(math.sqrt(a))


def residuals(res):
    sta = {}
    for l in open("data/stations.txt"):
        if not l.startswith("#"):
            p = l.split("|")
            sta.setdefault(p[1], (float(p[4]), float(p[5]), float(p[6]) / 1000.0))
    rel = list(csv.DictReader(open("data/relocated.csv")))
    pos_c = {int(r["event_id"][2:]): (float(r["cat_lat"]), float(r["cat_lon"]), float(r["cat_depth_km"]), 0.0) for r in rel}
    pos_r = {int(r["event_id"][2:]): (float(r["lat"]), float(r["lon"]), float(r["depth_km"]), float(r["ot_reloc_minus_ot_cat_s"]))
             for r in rel}
    for label, pos, key in (("catalogue", pos_c, "residuals_catalogue_locations"), ("relocated", pos_r, "residuals_relocated")):
        cache = {}

        def T(i, s, ph):
            if (i, s) not in cache:
                la, lo, z, _ = pos[i]
                sla, slo, el = sta[s]
                cache[(i, s)] = travel_time(S["MODEL_TOP"], S["MODEL_VP"], z, great_circle_km(la, lo, sla, slo), el)
            return cache[(i, s)] * (S["VPVS"] if ph == "S" else 1.0)
        for kind in ("ct", "cc"):
            r = {"P": [], "S": []}
            cur = None
            for line in opener(f"data/dt.{kind}.gz"):
                p = line.split()
                if p[0] == "#":
                    cur = (int(p[1]), int(p[2])) if int(p[1]) in pos and int(p[2]) in pos else None
                    continue
                if cur is None:
                    continue
                a, b = cur
                dt = float(p[1]) - float(p[2]) if kind == "ct" else float(p[1])
                ph = p[-1]
                r[ph].append(dt - (pos[a][3] + T(a, p[0], ph) - pos[b][3] - T(b, p[0], ph)))
            for ph, v in r.items():
                v = np.array(v)
                rec = res[key][f"{kind}{ph}"]
                med = float(np.median(np.abs(v)) * 1000)
                check(rec["n"] == len(v) and abs(med - rec["median_abs_ms"]) < 2.0,
                      f"residuals {label} {kind}{ph}: median {med:.2f} vs {rec['median_abs_ms']:.2f} ms")
    print("[B2] residuals recomputed with independent travel times")


# ------------------------------------------------------------------ B3
def normal(strike, dip):
    phi, d = math.radians(strike + 90), math.radians(dip)
    return np.array([math.sin(d) * math.sin(phi), math.sin(d) * math.cos(phi), math.cos(d)])


def ang(a, b):
    return math.degrees(math.acos(min(1.0, abs(float(a @ b)) / (np.linalg.norm(a) * np.linalg.norm(b)))))


def plane(res):
    rel_all = list(csv.DictReader(open("data/relocated.csv")))
    main_cid = Counter(r["cluster"] for r in rel_all).most_common(1)[0][0]
    rel = [r for r in rel_all if r["cluster"] == main_cid]
    check(len(rel) == res["main_cluster_events"], "main cluster size")
    t_ms = t_of(S["MAINSHOCK_TIME"])
    ref = res["reference_point"]
    check(abs(np.mean([float(r["lat"]) for r in rel]) - ref["lat"]) < 1e-6 and abs(np.mean([float(r["depth_km"]) for r in rel]) - ref["depth"]) < 1e-3,
          "reference point is the main-cluster mean")
    kx = 111.195 * math.cos(math.radians(ref["lat"]))
    X = np.array([[(float(r["lon"]) - ref["lon"]) * kx, (float(r["lat"]) - ref["lat"]) * 111.195, -(float(r["depth_km"]) - ref["depth"])]
                  for r in rel if r["event_id"] != S["MAINSHOCK_ID"] and t_of(r["origin_time"]) > t_ms])
    w = np.ones(len(X))
    for _ in range(30):
        c = (w[:, None] * X).sum(0) / w.sum()
        U, s, Vt = np.linalg.svd((X - c) * np.sqrt(w)[:, None], full_matrices=False)
        n = Vt[2]
        d = (X - c) @ n
        u = d / (4.685 * 1.4826 * (np.median(np.abs(d - np.median(d))) or 1e-9))
        wn = np.where(np.abs(u) < 1, (1 - u * u) ** 2, 0.0)
        if np.allclose(wn, w, atol=1e-6):
            break
        w = wn
    mf = res["main_fit"]
    check(len(X) == mf["n"] and ang(n, np.array(mf["normal"])) < 0.5, f"plane fit: {ang(n, np.array(mf['normal'])):.3f} deg")
    ev = np.sort(s ** 2)[::-1]
    check(abs(ev[2] / ev[1] - mf["planarity"]) < 1e-3, "planarity")
    Xc = X - X.mean(0)
    eu = np.sort(np.linalg.svd(Xc, compute_uv=False) ** 2)[::-1]
    check(abs(eu[2] / eu[1] - res["planarity_unweighted"]) < 1e-3, "unweighted planarity")
    nn = {k: normal(*v) for k, v in S["NODAL_PLANES"].items()}
    a = {k: ang(n, v) for k, v in nn.items()}
    for k in a:
        check(abs(a[k] - mf["angles"][k]) < 0.5, f"angle {k}")
    reps = json.load(open("data/reloc_replicates.json"))
    frac = Counter(min(nn, key=lambda k: ang(np.array(r["normal"]), nn[k])) for r in reps.values())
    for k in nn:
        check(abs(frac.get(k, 0) / len(reps) - res["replicates"]["fraction_closest"].get(k, 0)) < 1e-9, f"replicates {k}")
    sel = min(a, key=a.get)
    cond = res["conditions"]
    check(cond["planarity_ok"] == (mf["planarity"] <= S["PLANARITY_MAX"] and eu[2] / eu[1] <= S["PLANARITY_MAX"])
          and cond["angle_ok"] == (a[sel] <= S["ANGLE_MAX"])
          and cond["replicates_agree"] == (frac.get(sel, 0) / len(reps) >= S["REPLICATE_AGREEMENT"]), "conditions")
    syn = res["synthetic"]
    check(cond["synthetic_discriminates"] == (len(syn) == 2 and all(v["recovered"] for v in syn.values())), "synthetic condition")
    # refit the committed HypoDD outputs of the second model and the synthetic runs
    def fit_reloc(path):
        rows = [l.split() for l in open(path)]
        cid = Counter(r[23] for r in rows).most_common(1)[0][0]
        X = []
        for r in rows:
            if r[23] != cid or r[0] == S["MAINSHOCK_ID"][2:]:
                continue
            ot = datetime(int(r[10]), int(r[11]), int(r[12]), int(r[13]), int(r[14]), tzinfo=timezone.utc).timestamp() + float(r[15])
            if ot <= t_ms:
                continue
            X.append([(float(r[2]) - ref["lon"]) * kx, (float(r[1]) - ref["lat"]) * 111.195, -(float(r[3]) - ref["depth"])])
        X = np.array(X); w = np.ones(len(X))
        for _ in range(30):
            c = (w[:, None] * X).sum(0) / w.sum()
            _, _, Vt = np.linalg.svd((X - c) * np.sqrt(w)[:, None], full_matrices=False)
            nr = Vt[2]; d = (X - c) @ nr
            u = d / (4.685 * 1.4826 * (np.median(np.abs(d - np.median(d))) or 1e-9))
            wn = np.where(np.abs(u) < 1, (1 - u * u) ** 2, 0.0)
            if np.allclose(wn, w, atol=1e-6):
                break
            w = wn
        return nr
    nm2 = fit_reloc("data/hypodd/model2/hypoDD.reloc")
    c2 = min(nn, key=lambda k: ang(nm2, nn[k]))
    check(c2 == res["model2_fit"]["closest"] and cond["model2_agrees"] == (c2 == sel), f"model 2 refit {c2}")
    for name in S["NODAL_PLANES"]:
        ns = fit_reloc(f"data/hypodd/synthetic_{name}/hypoDD.reloc")
        a_true = ang(ns, nn[name])
        rec = min(nn, key=lambda k: ang(ns, nn[k])) == name and a_true <= S["ANGLE_MAX"]
        check(rec == syn[name]["recovered"] and abs(a_true - syn[name]["angle_to_true"]) < 0.5, f"synthetic refit {name}")
    expect = sel if all(cond.values()) else "cannot discriminate"
    check(res["decision"] == expect, f"decision {res['decision']} vs {expect}")
    post = res["not_preregistered"]["post_hoc"]
    for d, rec in post["damping_sensitivity"].items():
        nd = fit_reloc(f"data/hypodd/damping_{d}/hypoDD.reloc")
        check(ang(nd, normal(rec["strike"], rec["dip"])) < 0.5, f"damping {d} refit")
    for d, rec in post.get("convergence_3x_iterations", {}).items():
        nd = fit_reloc(f"data/hypodd/converge_{d}/hypoDD.reloc")
        check(ang(nd, normal(rec["strike"], rec["dip"])) < 0.5, f"convergence {d} refit")
    pos = {r["event_id"]: np.array([(float(r["lon"]) - ref["lon"]) * kx, (float(r["lat"]) - ref["lat"]) * 111.195,
                                    -float(r["depth_km"])]) for r in rel}
    dist = float(np.linalg.norm(pos[S["MAINSHOCK_ID"]] - pos["ci41365223"]))
    check(abs(dist - res["special_events"]["mainshock_to_M3.2_km"]) < 1e-3, f"mainshock-M3.2 distance {dist:.3f}")
    print(f"[B3] plane fit, replicates, refits and decision recomputed: {res['decision']}")


def main(as_path="aftershock_results.json"):
    hashes()
    tmeta = json.load(open(os.path.join(PARENT, "data/templates.json")))["templates"]
    rows = list(csv.DictReader(open("data/as_detections.csv")))
    cands = list(csv.DictReader(open("data/as_candidates.csv")))
    snippets(rows, tmeta)
    association(rows, cands)
    a_stats(json.load(open(as_path)), rows, cands)
    cc_spot()
    rr = json.load(open("reloc_results.json"))
    residuals(rr)
    plane(rr)
    if FAIL:
        print(f"VERIFICATION FAILED: {len(FAIL)} problem(s)"); sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(*sys.argv[1:])
