"""Matched-filter scan of the frozen scan days with the frozen templates.

Steps (see PLAN.md):
  python matched_filter.py templates   -> data/templates.npz, data/templates.json
  python matched_filter.py scan        -> data/detections_raw.csv (forward and reversed templates)
  python matched_filter.py snippets    -> data/detections.csv, data/snippets.npz (associated events)
"""
import csv, json, math, os, sys
from collections import defaultdict
import numpy as np
import scipy.fft as sfft
from scipy.signal import find_peaks
from obspy import UTCDateTime, read
import config as C

SR = C.SAMPLING_RATE
L = int(round(C.WINDOW_S * SR))            # template length in samples
PRE = C.PRE_PICK_S
EDGE = int(round(5.0 * SR))                # invalid margin around gaps
DAY_N = int(86400 * SR)
OVERLAP_N = int(60 * SR)                   # read 60 s of the next day
LOWEST_K = 8.0                             # store peaks down to 8 x MAD (robustness check)
os.makedirs("cache/proc", exist_ok=True)


# ----------------------------------------------------------------------------- processing
def process_stream(st, t0, n):
    """Return {channel: (data float64[n], valid bool[n])} on a 20 sps grid starting at t0."""
    out = {}
    for cha in C.CHANNELS:
        sel = st.select(channel=cha)
        if not sel:
            continue
        locs = defaultdict(int)
        for tr in sel:
            locs[tr.stats.location] += tr.stats.npts
        loc = "" if "" in locs else max(locs, key=locs.get)
        sel = sel.select(location=loc).copy()
        sel.merge(method=0, fill_value=None)
        data = np.zeros(n)
        valid = np.zeros(n, bool)
        for seg in sel.split():
            if seg.stats.npts < 30 * seg.stats.sampling_rate:
                continue
            seg.data = seg.data.astype(np.float64)
            seg.detrend("demean"); seg.detrend("linear")
            seg.taper(max_percentage=0.05, max_length=5.0, type="cosine")
            seg.filter("bandpass", freqmin=C.FREQMIN, freqmax=C.FREQMAX, corners=C.CORNERS, zerophase=True)
            # Resample onto the absolute grid t0 + k/SR (t0 is on that grid), so that templates and
            # continuous data from every station share sample times exactly (PLAN.md, deviation 4).
            i0 = math.ceil((seg.stats.starttime - t0) * SR - 1e-6)
            new_start = t0 + i0 / SR
            npts = int(math.floor((seg.stats.endtime - new_start) * SR + 1e-6)) + 1
            if npts < 30 * SR:
                continue
            seg.interpolate(sampling_rate=SR, method="lanczos", a=20, starttime=new_start, npts=npts)
            x = seg.data
            a, b = max(i0, 0), min(i0 + len(x), n)
            if b <= a:
                continue
            data[a:b] = x[a - i0:b - i0]
            valid[max(i0 + EDGE, 0):max(min(i0 + len(x) - EDGE, n), 0)] = True
        out[cha] = (data, valid)
    return out


def load_day(sta, day):
    """Processed day for one station: 24 h plus 60 s of the next day when available.

    The last 61 s of the previous day are prepended before filtering, so the start of a UTC
    day is not an artificial data edge (PLAN.md, deviation 1)."""
    path = f"cache/proc/{sta}.{day}.npz"
    if os.path.exists(path):
        z = np.load(path)
        return {k[:-6]: (z[k[:-6] + "_data"], z[k]) for k in z.files if k.endswith("_valid")}
    t0 = UTCDateTime(day)
    st = read(f"cache/days/{sta}.{day}.mseed")
    prev = (t0 - 86400).strftime('%Y-%m-%d')
    for f in (f"cache/days/{sta}.{prev}.mseed", f"cache/tails/{sta}.{prev}.mseed"):
        if os.path.exists(f):
            st += read(f, starttime=t0 - 61, endtime=t0)
            break
    nxt = f"cache/days/{sta}.{(t0 + 86400).strftime('%Y-%m-%d')}.mseed"
    if os.path.exists(nxt):
        st += read(nxt, starttime=t0 + 86400, endtime=t0 + 86400 + 61)
    res = {c: (d.astype(np.float32), v) for c, (d, v) in process_stream(st, t0, DAY_N + OVERLAP_N).items()}
    np.savez(path + ".tmp.npz", **{f"{c}_data": d for c, (d, v) in res.items()},
             **{f"{c}_valid": v for c, (d, v) in res.items()})
    os.replace(path + ".tmp.npz", path)
    return res


# ----------------------------------------------------------------------------- templates
def catalog():
    return {r["id"]: r for r in csv.DictReader(open("data/comcat.csv"))}


def build_templates():
    cat = catalog()
    ms = UTCDateTime(C.MAINSHOCK_TIME)
    times = sorted(UTCDateTime(r["time"]) for r in cat.values())
    picks = defaultdict(dict)
    for p in csv.DictReader(open("data/picks.csv")):
        ph = p["phase"].upper()[0]
        picks[p["event_id"]].setdefault(p["station"], {}).setdefault(ph, UTCDateTime(p["time"]))
    templates, meta, rejected = [], [], defaultdict(list)
    for ev in sorted(picks):
        r = cat[ev]
        t = UTCDateTime(r["time"])
        if ev == C.MAINSHOCK_ID or 0 <= t - ms <= C.TEMPLATE_EXCLUDE_AFTER_MAINSHOCK_S:
            rejected["mainshock_or_first_hour"].append(ev); continue
        if any(0 < abs(u - t) <= C.TEMPLATE_ISOLATION_S for u in times):
            rejected["not_isolated"].append(ev); continue
        chans = []
        for sta in C.STATIONS:
            pk = picks[ev].get(sta, {})
            if "P" not in pk:
                continue
            f = f"cache/templates/{ev}.{sta}.mseed"
            if not os.path.exists(f):
                continue
            w0 = UTCDateTime(math.floor((t - 120).timestamp * SR) / SR)   # on the absolute sample grid
            proc = process_stream(read(f), w0, int(240 * SR))
            p_t = pk["P"]
            s_t = pk.get("S", t + (p_t - t) * C.VP_VS)
            for cha, (d, v) in proc.items():
                ph_t = p_t if cha.endswith("Z") else s_t
                i = int(round((ph_t - PRE - w0) * SR))
                j = int(round((p_t - PRE - C.NOISE_WINDOW_S - w0) * SR))
                k = int(round((p_t - PRE - w0) * SR))
                if j < 0 or i + L > len(d) or not v[j:i + L].all():
                    continue
                win, noise = d[i:i + L], d[j:k]
                snr = np.sqrt(np.mean(win ** 2)) / max(np.sqrt(np.mean(noise ** 2)), 1e-30)
                if snr >= C.MIN_CHANNEL_SNR:
                    chans.append((sta, cha, w0 + i / SR, win.copy(), float(snr)))
        if len(chans) < C.MIN_TEMPLATE_CHANNELS:
            rejected["too_few_channels"].append(ev); continue
        ref = min(c[2] for c in chans)
        templates.append(chans)
        meta.append({"event_id": ev, "time": r["time"], "mag": float(r["mag"]), "magType": r["magType"],
                     "latitude": float(r["latitude"]), "longitude": float(r["longitude"]),
                     "depth": float(r["depth"]), "ref_time": str(ref),
                     "ref_minus_origin_s": float(ref - t),
                     "channels": [{"station": s, "channel": c, "moveout_samples": int(round((ts - ref) * SR)),
                                   "snr": snr} for s, c, ts, _, snr in chans]})
    arr = {f"t{i}": np.array([c[3] for c in chans]) for i, chans in enumerate(templates)}
    np.savez("data/templates.npz", **arr)
    json.dump({"templates": meta, "rejected": {k: v for k, v in rejected.items()}},
              open("data/templates.json", "w", newline=chr(10)), indent=1)
    print(len(meta), "templates;", {k: len(v) for k, v in rejected.items()})


def load_templates():
    meta = json.load(open("data/templates.json"))["templates"]
    z = np.load("data/templates.npz")
    return meta, [z[f"t{i}"] for i in range(len(meta))]


# ----------------------------------------------------------------------------- correlation
CHUNK = 32768


def channel_columns(meta, temps):
    """For each (station, channel): unit-norm demeaned template vectors, forward then reversed."""
    cols = defaultdict(list)
    for j, (m, T) in enumerate(zip(meta, temps)):
        for ci, ch in enumerate(m["channels"]):
            for rev in (0, 1):
                t = T[ci][::-1] if rev else T[ci]
                t = t - t.mean()
                cols[(ch["station"], ch["channel"])].append((2 * j + rev, ch["moveout_samples"], t / np.linalg.norm(t)))
    out = {}
    for key, lst in cols.items():
        out[key] = (np.array([c[0] for c in lst]), np.array([c[1] for c in lst]),
                    np.array([c[2] for c in lst], dtype=np.float32))
    return out


def scan_day(day, meta, temps, cols):
    """Network statistic for every template (forward and reversed) on one UTC day.

    Returns candidate peaks above LOWEST_K x MAD as rows."""
    t0 = UTCDateTime(day)
    chans = {}
    for sta in C.STATIONS:
        if not os.path.exists(f"cache/days/{sta}.{day}.mseed"):
            continue
        for cha, (d, v) in load_day(sta, day).items():
            chans[(sta, cha)] = (d, v)
    nt = 2 * len(meta)
    mm_path = f"cache/S_{day}.f16"
    S_all = np.lib.format.open_memmap(mm_path, mode="w+", dtype=np.float16, shape=(nt, DAY_N))
    for s in range(0, DAY_N, CHUNK):
        n = min(CHUNK, DAY_N - s)
        S = np.zeros((nt, n), np.float32)
        nv = np.zeros((nt, n), np.int8)
        for key, (colid, mo, Tk) in cols.items():
            if key not in chans:
                continue
            d, v = chans[key]
            a = s + int(mo.min()); b = s + n + int(mo.max())
            W = np.lib.stride_tricks.sliding_window_view(d[a:b + L - 1], L)
            ci = np.concatenate([[0], np.cumsum(~v[a:b + L - 1], dtype=np.int32)])
            s1 = W.sum(axis=1, dtype=np.float64)
            s2 = np.einsum("ij,ij->i", W, W, dtype=np.float64)
            norm = np.sqrt(np.maximum(s2 - s1 * s1 / L, 0.0))
            ok = (ci[L:] - ci[:-L]) == 0
            ok &= norm > 1e-6 * max(float(np.median(norm)), 1e-30)
            R = Tk @ W.T
            R /= np.where(ok, norm, np.inf).astype(np.float32)
            okf = ok.astype(np.int8)
            for r, (c, m_) in enumerate(zip(colid, mo)):
                off = int(m_) - int(mo.min())
                S[c] += R[r, off:off + n]
                nv[c] += okf[off:off + n]
        enough = nv >= C.MIN_CHANNELS_AT_DETECTION
        S_all[:, s:s + n] = np.where(enough, S / np.maximum(nv, 1), np.nan).astype(np.float16)
    rows = []
    for c in range(nt):
        x = np.asarray(S_all[c], dtype=np.float32)
        fin = np.isfinite(x)
        if fin.sum() < 3600 * SR:
            continue
        med = float(np.median(x[fin]))
        mad = float(np.median(np.abs(x[fin] - med)))
        if mad <= 0:
            continue
        x[~fin] = -1.0
        peaks, _ = find_peaks(x, height=LOWEST_K * mad, distance=int(C.PEAK_SEPARATION_S * SR))
        j, rev = divmod(c, 2)
        for p in peaks:
            rows.append([rev, meta[j]["event_id"], j, day, str(t0 + p / SR), int(p), f"{x[p]:.4f}", f"{mad:.6f}"])
    del S_all
    os.remove(mm_path)
    return rows


def scan():
    meta, temps = load_templates()
    cols = channel_columns(meta, temps)
    os.makedirs("cache/scan", exist_ok=True)
    for day in C.SCAN_DAYS:
        part = f"cache/scan/{day}.csv"
        if os.path.exists(part):
            continue
        rows = scan_day(day, meta, temps, cols)
        with open(part + ".tmp", "w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
        os.replace(part + ".tmp", part)
        print("scanned", day, len(rows), "candidate peaks", flush=True)
    with open("data/candidates_raw.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["reversed", "template_id", "template_index", "day", "ref_time", "sample", "netcc_f16", "mad"])
        for day in C.SCAN_DAYS:
            w.writerows(csv.reader(open(f"cache/scan/{day}.csv")))


def exact_netcc(meta, temps, j, rev, day, p, cache):
    """Exact float64 network statistic and per-channel values at sample p."""
    m, T = meta[j], temps[j]
    ccs, ratios, data = [], [], []
    for ci, ch in enumerate(m["channels"]):
        key = (ch["station"], day)
        if key not in cache:
            cache[key] = load_day(ch["station"], day) if os.path.exists(f"cache/days/{ch['station']}.{day}.mseed") else {}
        dv = cache[key].get(ch["channel"])
        i = p + ch["moveout_samples"]
        if dv is None or i < 0 or i + L > len(dv[0]) or not dv[1][i:i + L].all():
            data.append(np.full(L, np.nan)); ccs.append(np.nan); ratios.append(np.nan); continue
        x = dv[0][i:i + L].astype(np.float64)
        t = (T[ci][::-1] if rev else T[ci]).astype(np.float64)
        tm, xm = t - t.mean(), x - x.mean()
        den = math.sqrt(np.dot(tm, tm) * np.dot(xm, xm))
        ccs.append(float(np.dot(tm, xm) / den) if den > 0 else 0.0)
        ratios.append(float(np.dot(x, t) / np.dot(t, t)))
        data.append(x)
    ccs = np.array(ccs)
    nvalid = int(np.isfinite(ccs).sum())
    net = float(np.nanmean(ccs)) if nvalid >= C.MIN_CHANNELS_AT_DETECTION else float("nan")
    return net, nvalid, ccs, np.array(ratios), np.array(data)


# ----------------------------------------------------------------------------- association
THRESHOLDS = (8.0, 9.0, 12.0)


def associate(cands, k, template_filter=None):
    """Merge candidates (one direction) whose origin estimates lie within ASSOCIATION_S.

    A cluster grows while consecutive origin estimates are at most ASSOCIATION_S apart.
    The candidate with the highest exact network correlation represents the cluster."""
    sel = [c for c in cands if c["ratio"] >= k and (template_filter is None or c["template_id"] in template_filter)]
    sel.sort(key=lambda c: (c["origin_ts"], c["template_id"]))
    events, cur, last = [], [], None
    for c in sel:
        if cur and c["origin_ts"] - last > C.ASSOCIATION_S:
            events.append(max(cur, key=lambda x: (x["netcc"], x["template_id"])))
            cur = []
        cur.append(c)
        last = c["origin_ts"]
    if cur:
        events.append(max(cur, key=lambda x: (x["netcc"], x["template_id"])))
    return events


def in_scan_windows(t):
    return any(UTCDateTime(a) <= t < UTCDateTime(b) for a, b in C.WINDOWS.values())


def exact():
    """Recompute every candidate peak in float64, then associate and save snippets."""
    meta, temps = load_templates()
    mi = {m["event_id"]: i for i, m in enumerate(meta)}
    raw = list(csv.DictReader(open("data/candidates_raw.csv")))
    raw.sort(key=lambda r: (r["day"], r["template_id"], r["reversed"], int(r["sample"])))
    cands, cache, cur_day = [], {}, None
    for r in raw:
        if r["day"] != cur_day:
            cache, cur_day = {}, r["day"]
        j, rev, p, mad = mi[r["template_id"]], int(r["reversed"]), int(r["sample"]), float(r["mad"])
        best = None
        for q in (p - 1, p, p + 1):
            if not 0 <= q < DAY_N:
                continue
            net, nv, *_ = exact_netcc(meta, temps, j, rev, r["day"], q, cache)
            if np.isfinite(net) and (best is None or net > best[1]):
                best = (q, net, nv)
        if best is None or best[1] < LOWEST_K * mad:
            continue
        q, net, nv = best
        ref = UTCDateTime(r["day"]) + q / SR
        origin = ref - meta[j]["ref_minus_origin_s"]
        cands.append({"reversed": rev, "template_id": r["template_id"], "day": r["day"], "sample": q,
                      "ref_time": str(ref), "origin_time": str(origin), "origin_ts": origin.timestamp,
                      "netcc": round(net, 6), "n_channels": nv, "mad": mad, "ratio": round(net / mad, 4)})
    keys = ["reversed", "template_id", "day", "sample", "ref_time", "origin_time", "netcc", "n_channels", "mad", "ratio"]
    with open("data/candidates.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys, lineterminator="\n", extrasaction="ignore")
        w.writeheader(); w.writerows(cands)
    outside = {m["event_id"] for m in meta if not in_scan_windows(UTCDateTime(m["time"]))}
    rows, snips, cache, cur_day = [], {}, {}, None
    jobs = []
    for rev in (0, 1):
        pool = [c for c in cands if c["reversed"] == rev]
        for k in THRESHOLDS:
            for subset, filt in (("all", None), ("recall", outside)):
                if subset == "recall" and (rev or k != 9.0):
                    continue
                for e in associate(pool, k, filt):
                    jobs.append((rev, k, subset, e))
    jobs.sort(key=lambda x: x[3]["day"])
    for rev, k, subset, e in jobs:
        if e["day"] != cur_day:
            cache, cur_day = {}, e["day"]
        j = mi[e["template_id"]]
        net, nv, ccs, ratios, data = exact_netcc(meta, temps, j, rev, e["day"], e["sample"], cache)
        use = np.isfinite(ccs) & (ccs >= 0.3) & (ratios > 0)
        dmag = float(np.median(np.log10(ratios[use]))) if use.any() else float("nan")
        row = {"direction": "reversed" if rev else "forward", "k": k, "subset": subset,
               "origin_time": e["origin_time"], "ref_time": e["ref_time"], "day": e["day"], "sample": e["sample"],
               "template_id": e["template_id"], "template_mag": meta[j]["mag"], "netcc": e["netcc"],
               "mad": e["mad"], "ratio": e["ratio"], "n_channels": nv, "n_mag_channels": int(use.sum()),
               "magnitude": round(meta[j]["mag"] + dmag, 3) if use.any() else ""}
        if k == 9.0 and subset == "all":
            row["snippet"] = f"{row['direction'][0]}{len(snips)}"
            snips[row["snippet"]] = data.astype(np.float32)
        else:
            row["snippet"] = ""
        rows.append(row)
    rows.sort(key=lambda r: (r["direction"], r["k"], r["subset"], r["origin_time"]))
    with open("data/detections.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), lineterminator="\n")
        w.writeheader(); w.writerows(rows)
    np.savez_compressed("data/snippets.npz", **snips)
    from collections import Counter
    print(len(cands), "exact candidates;", Counter((r["direction"], r["k"], r["subset"]) for r in rows))


if __name__ == "__main__":
    {"templates": build_templates, "scan": scan, "exact": exact}[sys.argv[1]]()
