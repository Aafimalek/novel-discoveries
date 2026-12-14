"""Part A: template-matching scan of window A with the parent detector, unchanged.

python aftershocks.py scan    -> data/as_candidates_raw.csv
python aftershocks.py exact   -> data/as_candidates.csv, data/as_detections.csv, data/as_snippets.npz
Reuses the parent's processing, correlation and exact-recompute functions. Only the file
locations and the day list differ. Raw data and caches live in sequence/cache/.
"""
import csv, json, os, sys
from collections import Counter
import numpy as np
from obspy import UTCDateTime, read

HERE = os.path.dirname(os.path.abspath(__file__))
PARENT = os.path.dirname(HERE)
os.chdir(HERE)
sys.path.insert(0, PARENT)
import matched_filter as M          # parent detector (frozen)
import config_seq as S

os.makedirs("cache/proc", exist_ok=True)
os.makedirs("cache/scan", exist_ok=True)
L, SR = M.L, M.SR


def load_templates():
    meta = json.load(open(os.path.join(PARENT, "data/templates.json")))["templates"]
    z = np.load(os.path.join(PARENT, "data/templates.npz"))
    return meta, [z[f"t{i}"] for i in range(len(meta))]


def load_day_seq(sta, day):
    """Same processing as the parent load_day, with sequence/cache files and window-A neighbours."""
    path = f"cache/proc/{sta}.{day}.npz"
    if os.path.exists(path):
        z = np.load(path)
        return {k[:-6]: (z[k[:-6] + "_data"], z[k]) for k in z.files if k.endswith("_valid")}
    t0 = UTCDateTime(day)
    st = read(f"cache/days/{sta}.{day}.mseed")
    i = S.A_DAYS.index(day)
    prev = f"cache/days/{sta}.{S.A_DAYS[i - 1]}.mseed" if i > 0 else f"cache/days/{sta}.{S.A_PREV_TAIL}.tail.mseed"
    nxt = f"cache/days/{sta}.{S.A_DAYS[i + 1]}.mseed" if i + 1 < len(S.A_DAYS) else f"cache/days/{sta}.{S.A_NEXT_TAIL}.head.mseed"
    if os.path.exists(prev):
        st += read(prev, starttime=t0 - 61, endtime=t0)
    if os.path.exists(nxt):
        st += read(nxt, starttime=t0 + 86400, endtime=t0 + 86400 + 61)
    res = {c: (d.astype(np.float32), v) for c, (d, v) in M.process_stream(st, t0, M.DAY_N + M.OVERLAP_N).items()}
    np.savez(path + ".tmp.npz", **{f"{c}_data": d for c, (d, v) in res.items()},
             **{f"{c}_valid": v for c, (d, v) in res.items()})
    os.replace(path + ".tmp.npz", path)
    return res


# The parent's scan_day and exact_netcc look up load_day as a module global. Point it at our files.
M.load_day = load_day_seq


def scan(days=None, k=0, n=1):
    meta, temps = load_templates()
    cols = M.channel_columns(meta, temps)
    for day in (days or S.A_DAYS)[k::n]:
        part = f"cache/scan/{day}.csv"
        if os.path.exists(part):
            continue
        rows = M.scan_day(day, meta, temps, cols)
        with open(part + ".tmp", "w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
        os.replace(part + ".tmp", part)
        print("scanned", day, len(rows), flush=True)


def concat():
    with open("data/as_candidates_raw.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["reversed", "template_id", "template_index", "day", "ref_time", "sample", "netcc_f16", "mad"])
        for day in S.A_DAYS:
            w.writerows(csv.reader(open(f"cache/scan/{day}.csv")))


def in_A(t):
    return UTCDateTime(S.WINDOW_A[0]) <= t < UTCDateTime(S.WINDOW_A[1])


def exact():
    concat()
    meta, temps = load_templates()
    mi = {m["event_id"]: i for i, m in enumerate(meta)}
    raw = list(csv.DictReader(open("data/as_candidates_raw.csv")))
    raw.sort(key=lambda r: (r["day"], r["template_id"], r["reversed"], int(r["sample"])))
    cands, cache, cur = [], {}, None
    for r in raw:
        if r["day"] != cur:
            cache, cur = {}, r["day"]
        j, rev, p, mad = mi[r["template_id"]], int(r["reversed"]), int(r["sample"]), float(r["mad"])
        ref0 = UTCDateTime(r["day"]) + p / SR
        if not in_A(ref0 - meta[j]["ref_minus_origin_s"]) and not in_A(ref0 - meta[j]["ref_minus_origin_s"] + 5):
            continue
        best = None
        for q in (p - 1, p, p + 1):
            if not 0 <= q < M.DAY_N:
                continue
            net, nv, *_ = M.exact_netcc(meta, temps, j, rev, r["day"], q, cache)
            if np.isfinite(net) and (best is None or net > best[1]):
                best = (q, net, nv)
        if best is None or best[1] < M.LOWEST_K * mad:
            continue
        q, net, nv = best
        ref = UTCDateTime(r["day"]) + q / SR
        origin = ref - meta[j]["ref_minus_origin_s"]
        if not in_A(origin):
            continue
        cands.append({"reversed": rev, "template_id": r["template_id"], "day": r["day"], "sample": q,
                      "ref_time": str(ref), "origin_time": str(origin), "origin_ts": origin.timestamp,
                      "netcc": round(net, 6), "n_channels": nv, "mad": mad, "ratio": round(net / mad, 4)})
    keys = ["reversed", "template_id", "day", "sample", "ref_time", "origin_time", "netcc", "n_channels", "mad", "ratio"]
    with open("data/as_candidates.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys, lineterminator="\n", extrasaction="ignore")
        w.writeheader(); w.writerows(cands)
    jobs = []
    for rev in (0, 1):
        pool = [c for c in cands if c["reversed"] == rev]
        for k in M.THRESHOLDS:
            for e in M.associate(pool, k):
                jobs.append((rev, k, e))
    jobs.sort(key=lambda x: x[2]["day"])
    rows, snips, cache, cur = [], {}, {}, None
    for rev, k, e in jobs:
        if e["day"] != cur:
            cache, cur = {}, e["day"]
        j = mi[e["template_id"]]
        net, nv, ccs, ratios, data = M.exact_netcc(meta, temps, j, rev, e["day"], e["sample"], cache)
        use = np.isfinite(ccs) & (ccs >= 0.3) & (ratios > 0)
        dmag = float(np.median(np.log10(ratios[use]))) if use.any() else float("nan")
        row = {"direction": "reversed" if rev else "forward", "k": k, "origin_time": e["origin_time"],
               "ref_time": e["ref_time"], "day": e["day"], "sample": e["sample"], "template_id": e["template_id"],
               "template_mag": meta[j]["mag"], "netcc": e["netcc"], "mad": e["mad"], "ratio": e["ratio"],
               "n_channels": nv, "n_mag_channels": int(use.sum()),
               "magnitude": round(meta[j]["mag"] + dmag, 3) if use.any() else "", "snippet": ""}
        if k == 9.0:
            row["snippet"] = f"{row['direction'][0]}{len(snips)}"
            snips[row["snippet"]] = data.astype(np.float32)
        rows.append(row)
    rows.sort(key=lambda r: (r["direction"], r["k"], r["origin_time"]))
    with open("data/as_detections.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), lineterminator="\n")
        w.writeheader(); w.writerows(rows)
    np.savez_compressed("data/as_snippets.npz", **snips)
    print(len(cands), "exact candidates in A;", Counter((r["direction"], r["k"]) for r in rows))


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "scan":
        k, n = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
        scan(None, k, n)
    elif cmd == "exact":
        exact()
