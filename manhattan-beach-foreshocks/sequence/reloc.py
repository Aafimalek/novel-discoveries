"""Part B: double-difference relocation with HypoDD (sequence/PLAN.md).

python reloc.py prep        # station.dat, phase.pha, ph2dt -> runs/base/{dt.ct,event.dat,event.sel}
python reloc.py cc          # runs/base/dt.cc, data/cc_spotcheck.npz, data/cc_stats.json
python reloc.py main        # damping rule, primary run -> runs/main
python reloc.py resample    # station jackknife, pair bootstrap, second velocity model
python reloc.py synthetic   # synthetic recovery test on both nodal planes
HypoDD (github.com/fwaldhauser/HypoDD, commit fb40407) is built in WSL; see README.
"""
import csv, json, math, os, random, re, shutil, subprocess, sys
from collections import defaultdict
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
import config_seq as S

WSL_HOME_BIN = "~/ddtools/HypoDD/src"
RUNS = "runs"
os.makedirs(RUNS, exist_ok=True)


# ----------------------------------------------------------------------------- helpers
def wsl_path(p):
    p = os.path.abspath(p).replace("\\", "/")
    return "/mnt/" + p[0].lower() + p[2:]


def wsl(cmd, cwd):
    r = subprocess.run(["wsl", "-d", "Ubuntu", "--", "bash", "-lc", f"cd '{wsl_path(cwd)}' && {cmd}"],
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def iso_parse(s):
    from datetime import datetime, timezone
    s = s.rstrip("Z")
    base, _, frac = s.partition(".")
    t = datetime.strptime(base, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp()
    return t + (float("0." + frac) if frac else 0.0)


def station_table():
    sta = {}
    for l in open("data/stations.txt"):
        if l.startswith("#"):
            continue
        p = l.rstrip("\n").split("|")
        sta.setdefault(p[1], (float(p[4]), float(p[5]), float(p[6])))
    return sta


def dist_km(la, lo, la0=S.MAINSHOCK_LAT, lo0=S.MAINSHOCK_LON):
    return math.hypot((la - la0) * 111.195, (lo - lo0) * 111.195 * math.cos(math.radians(la0)))


def events():
    ev = list(csv.DictReader(open("data/reloc_events.csv")))
    for e in ev:
        e["id"] = int(e["event_id"][2:])
        e["ot"] = round(iso_parse(e["origin_time"]), 2)     # HypoDD keeps origin times to 0.01 s
    return ev


# ----------------------------------------------------------------------------- prep
def prep():
    base = os.path.join(RUNS, "base")
    os.makedirs(base, exist_ok=True)
    sta = station_table()
    ev = events()
    evmap = {e["event_id"]: e for e in ev}
    picks = list(csv.DictReader(open("data/reloc_picks.csv")))
    used = sorted({p["station"] for p in picks})
    with open(os.path.join(base, "station.dat"), "w", newline="\n") as f:
        for s in used:
            la, lo, el = sta[s]
            f.write(f"{s:<7s} {la:10.5f} {lo:11.5f} {el:7.0f}\n")
    from datetime import datetime, timezone
    by_ev = defaultdict(list)
    for p in picks:
        by_ev[p["event_id"]].append(p)
    with open(os.path.join(base, "phase.pha"), "w", newline="\n") as f:
        for e in ev:
            t = datetime.fromtimestamp(e["ot"], timezone.utc)
            sec = t.second + t.microsecond / 1e6
            f.write(f"# {t.year:4d} {t.month:2d} {t.day:2d} {t.hour:2d} {t.minute:2d} {sec:5.2f} "
                    f"{float(e['latitude']):9.5f} {float(e['longitude']):10.5f} {float(e["depth_km"]):7.3f} "
                    f"{float(e['mag']):4.2f} 0.00 0.00 0.00 {e['id']:10d}\n")
            seen = set()
            for p in sorted(by_ev[e["event_id"]], key=lambda p: (p["station"], p["phase"])):
                ph = p["phase"][0].upper()
                if ph not in "PS" or (p["station"], ph) in seen:
                    continue
                seen.add((p["station"], ph))
                tt = iso_parse(p["time"]) - e["ot"]
                if not 0 < tt < 60:
                    continue
                f.write(f"{p['station']:<7s} {tt:8.3f} {float(p['time_weight']):6.3f}   {ph}\n")
    P = S.PH2DT
    open(os.path.join(base, "ph2dt.inp"), "w", newline="\n").write(
        "* ph2dt.inp\nstation.dat\nphase.pha\n*MINWGHT MAXDIST MAXSEP MAXNGH MINLNK MINOBS MAXOBS\n"
        f"{P['MINWGHT']} {P['MAXDIST']} {P['MAXSEP']} {P['MAXNGH']} {P['MINLNK']} {P['MINOBS']} {P['MAXOBS']}\n")
    code, out = wsl(f"{WSL_HOME_BIN}/ph2dt/ph2dt ph2dt.inp", base)
    print(out[-1500:])
    assert code == 0 and os.path.exists(os.path.join(base, "dt.ct"))


def read_dt(path):
    """[(id1, id2, otc, [(sta, a, b, w, pha)])] for dt.ct (a,b = tt1, tt2) or dt.cc (a = dt, b = None)."""
    pairs, cur = [], None
    for line in open(path):
        p = line.split()
        if not p:
            continue
        if p[0] == "#":
            cur = (int(p[1]), int(p[2]), float(p[3]) if len(p) > 3 else 0.0, [])
            pairs.append(cur)
        elif len(p) == 5:
            cur[3].append((p[0], float(p[1]), float(p[2]), float(p[3]), p[4]))
        else:
            cur[3].append((p[0], float(p[1]), None, float(p[2]), p[3]))
    return pairs


def write_dt(path, pairs, cc):
    with open(path, "w", newline="\n") as f:
        for id1, id2, otc, obs in pairs:
            f.write(f"# {id1:10d} {id2:10d}" + (f" {otc:8.3f}\n" if cc else "\n"))
            for s, a, b, w, ph in obs:
                if cc:
                    f.write(f"{s:<7s} {a:9.5f} {w:6.4f} {ph}\n")
                else:
                    f.write(f"{s:<7s} {a:8.3f} {b:8.3f} {w:6.4f} {ph}\n")


# ----------------------------------------------------------------------------- cross-correlation
def cc():
    from obspy import read, UTCDateTime
    base = os.path.join(RUNS, "base")
    ev = {e["id"]: e for e in events()}
    sta = station_table()
    cc_sta = {s for s, (la, lo, el) in sta.items() if dist_km(la, lo) <= S.CC_STATION_RADIUS_KM}
    ct = read_dt(os.path.join(base, "dt.ct"))
    picks = defaultdict(dict)
    for p in csv.DictReader(open("data/reloc_picks.csv")):
        ph = p["phase"][0].upper()
        picks[int(p["event_id"][2:])].setdefault((p["station"], ph), iso_parse(p["time"]))
    ms = int(S.MAINSHOCK_ID[2:])
    ct = [p for p in ct if ms not in (p[0], p[1])]       # mainshock: picks only (PLAN deviation 2)
    need = defaultdict(set)
    for id1, id2, _, obs in ct:
        for s, *_r, ph in obs:
            if s in cc_sta:
                need[id1].add((s, ph)); need[id2].add((s, ph))
    sr = 100.0
    lag_n = int(round(S.CC_MAXLAG * sr))
    win = {"P": S.CC_P_WIN, "S": S.CC_S_WIN}
    comps = {"P": ["Z"], "S": ["N", "E"]}
    windows = {}    # (id, sta, ph, comp) -> (data_ext, t_start_unextended)
    for eid, keys in sorted(need.items()):
        path = f"cache/events/ci{eid}.mseed"
        if not os.path.exists(path):
            continue
        st = read(path)
        st.merge(method=0, fill_value=None)
        for (s, ph) in keys:
            if (s, ph) not in picks[eid]:
                continue
            pk = picks[eid][(s, ph)]
            w0, w1 = win[ph]
            for c in comps[ph]:
                sel = [tr for tr in st if tr.stats.station == s and tr.stats.channel.endswith(c)
                       and tr.stats.channel.startswith("HH") and abs(tr.stats.sampling_rate - sr) < 1e-6]
                if not sel:
                    continue
                tr = sel[0].copy()
                if np.ma.isMaskedArray(tr.data):
                    continue
                tr.data = tr.data.astype(np.float64)
                tr.detrend("demean"); tr.detrend("linear"); tr.taper(0.05)
                tr.filter("bandpass", freqmin=S.CC_BAND[0], freqmax=S.CC_BAND[1], corners=4, zerophase=True)
                t0 = tr.stats.starttime.timestamp
                n0 = int(round((pk + w0 - t0) * sr))
                nw = int(round((w1 - w0) * sr)) + 1
                a, b = n0 - lag_n, n0 + nw + lag_n
                if a < 0 or b > tr.stats.npts:
                    continue
                windows[(eid, s, ph, c)] = (tr.data[a:b].copy(), t0 + n0 / sr)
    print(len(windows), "windows")
    out_pairs, spot_pool, nmeas = [], [], 0
    for id1, id2, _, obs in ct:
        o = []
        for s, *_r, ph in obs:
            best = None
            for c in comps[ph]:
                A, B = windows.get((id1, s, ph, c)), windows.get((id2, s, ph, c))
                if A is None or B is None:
                    continue
                xa = A[0][lag_n:len(A[0]) - lag_n]
                res = xcorr(xa, B[0], lag_n)
                nmeas += 1
                if res is None:
                    continue
                ccv, lag_s = res[0], res[1] / sr
                dt = (A[1] - ev[id1]["ot"]) - (B[1] + lag_s - ev[id2]["ot"])
                if best is None or ccv > best[0]:
                    best = (ccv, dt, c, lag_s)
            if best and best[0] >= S.CC_MIN:
                o.append((s, best[1], None, best[0] ** 2, ph))
                spot_pool.append((id1, id2, s, ph, best[2], best[0], best[1]))
        if o:
            out_pairs.append((id1, id2, 0.0, o))
    write_dt(os.path.join(base, "dt.cc"), out_pairs, cc=True)
    # spot-check snippets
    rng = random.Random(S.SEED)
    spot = rng.sample(spot_pool, min(S.SPOTCHECK_N, len(spot_pool)))
    arr, meta = {}, []
    for k, (id1, id2, s, ph, c, ccv, dt) in enumerate(spot):
        A, B = windows[(id1, s, ph, c)], windows[(id2, s, ph, c)]
        arr[f"a{k}"] = A[0].astype(np.float64); arr[f"b{k}"] = B[0].astype(np.float64)
        meta.append({"k": k, "id1": id1, "id2": id2, "sta": s, "phase": ph, "comp": c, "cc": ccv, "dt": dt,
                     "ta": A[1], "tb": B[1], "ot1": ev[id1]["ot"], "ot2": ev[id2]["ot"], "lag_n": lag_n, "sr": sr})
    np.savez_compressed("data/cc_spotcheck.npz", **arr)
    json.dump(meta, open("data/cc_spotcheck.json", "w", newline="\n"), indent=0)
    # triplet closure on P
    d = {}
    for id1, id2, _, o in out_pairs:
        for s, dt, _, w, ph in o:
            d[(id1, id2, s, ph)] = dt; d[(id2, id1, s, ph)] = -dt
    links = defaultdict(set)
    for (a, b, s, ph) in d:
        links[(a, s, ph)].add(b)
    clos = []
    for (a, s, ph), bs in links.items():
        bl = sorted(bs)
        for i in range(len(bl)):
            for j in range(i + 1, len(bl)):
                b, c = bl[i], bl[j]
                if a < b < c and (b, c, s, ph) in d:
                    clos.append((ph, d[(a, b, s, ph)] + d[(b, c, s, ph)] + d[(c, a, s, ph)]))
    stats = {"windows": len(windows), "measurements": nmeas, "accepted": sum(len(o) for *_x, o in out_pairs),
             "pairs_with_cc": len(out_pairs), "cc_stations": sorted(cc_sta)}
    for ph in "PS":
        v = np.array([x for p, x in clos if p == ph])
        if len(v):
            stats[f"triplet_closure_{ph}"] = {"n": int(len(v)), "median_abs_ms": float(np.median(np.abs(v)) * 1000),
                                              "p90_abs_ms": float(np.percentile(np.abs(v), 90) * 1000)}
    json.dump(stats, open("data/cc_stats.json", "w", newline="\n"), indent=1)
    print({k: v for k, v in stats.items() if k != "cc_stations"})


def xcorr(xa, xb_ext, lag_n):
    """Normalised correlation of window xa against xb_ext over lags -lag_n..lag_n; parabolic peak."""
    n = len(xa)
    a = xa - xa.mean()
    na = math.sqrt(float(a @ a))
    if na == 0:
        return None
    c = np.empty(2 * lag_n + 1)
    for k, l in enumerate(range(-lag_n, lag_n + 1)):
        seg = xb_ext[lag_n + l:lag_n + l + n]
        b = seg - seg.mean()
        nb = math.sqrt(float(b @ b))
        c[k] = (a @ b) / (na * nb) if nb > 0 else 0.0
    k = int(np.argmax(c))
    if k == 0 or k == len(c) - 1:
        return None
    den = c[k - 1] - 2 * c[k] + c[k + 1]
    delta = 0.5 * (c[k - 1] - c[k + 1]) / den if den != 0 else 0.0
    return float(c[k]), (k - lag_n) + delta


# ----------------------------------------------------------------------------- HypoDD runs
def write_inp(run, damp, model=(S.MODEL_TOP, S.MODEL_VP), sets=S.HYPODD_SETS):
    lines = ["hypoDD_2", "dt.cc", "dt.ct", "event.sel", "station.dat",
             "hypoDD.loc", "hypoDD.reloc", "hypoDD.sta", "hypoDD.res", "hypoDD.src",
             "* IDAT IPHA DIST", f"3 3 {S.PH2DT['MAXDIST']}",
             "* OBSCC OBSCT MINDIST MAXDIST MAXGAP", "0 8 -999 -999 -999",
             "* ISTART ISOLV IAQ NSET", f"2 2 0 {len(sets)}",
             "* NITER WTCCP WTCCS WRCC WDCC WTCTP WTCTS WRCT WDCT DAMP"]
    for s in sets:
        lines.append(" ".join(str(x) for x in s) + f" {damp}")
    top, vp = model
    lines += ["* IMOD", "0", "* NLAY RATIO", f"{len(top)} {S.VPVS}",
              " ".join(f"{x:.2f}" for x in top), " ".join(f"{x:.2f}" for x in vp),
              "* CID", "0", "* ID", ""]
    open(os.path.join(run, "hypoDD.inp"), "w", newline="\n").write("\n".join(lines))


def run_hypodd(run, damp, model=(S.MODEL_TOP, S.MODEL_VP), dtcc=None, dtct=None, station=None, sets=S.HYPODD_SETS):
    os.makedirs(run, exist_ok=True)
    base = os.path.join(RUNS, "base")
    for name, src in (("dt.cc", dtcc), ("dt.ct", dtct), ("event.sel", None), ("station.dat", station)):
        shutil.copy(src or os.path.join(base, name), os.path.join(run, name))
    write_inp(run, damp, model, sets)
    for f in ("hypoDD.reloc", "hypoDD.log", "hypoDD.stdout"):
        if os.path.exists(os.path.join(run, f)):
            os.remove(os.path.join(run, f))
    code, out = wsl(f"{WSL_HOME_BIN}/hypoDD/hypoDD hypoDD.inp > hypoDD.stdout 2>&1", run)
    assert code == 0, (run, code, out[-500:])
    n_reloc = sum(1 for _ in open(os.path.join(run, "hypoDD.reloc")))
    assert n_reloc > 100, (run, n_reloc)
    log = open(os.path.join(run, "hypoDD.log"), errors="replace").read()
    cnds = [float(x) for x in re.findall(r"acond \(CND\)=\s*([0-9.]+)", log)]
    # HypoDD relocates clusters in order of size, one LSQR solve per iteration. The first NITER values
    # belong to cluster 1, the main cluster (PLAN deviation 9: the last value belongs to the smallest cluster).
    n_it = sum(st[0] for st in sets)
    return {"code": code, "n_reloc": n_reloc, "cnd_last": cnds[n_it - 1] if len(cnds) >= n_it else None,
            "cnd_last_other_clusters": cnds[n_it:][-1:] , "n_cnd": len(cnds), "iterations": iteration_table(run)}


def iteration_table(run):
    """HypoDD's per-iteration summary (stdout): RMS of catalogue and correlation residuals in ms."""
    rows, cluster = [], None
    for l in open(os.path.join(run, "hypoDD.stdout"), errors="replace"):
        if "RELOCATION OF CLUSTER:" in l:
            cluster = int(l.split(":")[1].split()[0])
        p = l.split()
        if cluster == 1 and len(p) == 17 and p[0].isdigit() and p[1].isdigit():
            rows.append({"it": int(p[0]), "ev_pct": int(p[2]), "ct_pct": int(p[3]), "cc_pct": int(p[4]),
                         "rmsct_ms": float(p[5]), "rmscc_ms": float(p[7]), "cnd": float(p[16])})
    return rows


def read_reloc(run):
    out = []
    path = os.path.join(run, "hypoDD.reloc")
    if not os.path.exists(path):
        return out
    for l in open(path):
        p = l.split()
        from datetime import datetime, timezone
        sec = float(p[15])
        ot = datetime(int(p[10]), int(p[11]), int(p[12]), int(p[13]), int(p[14]), tzinfo=timezone.utc).timestamp() + sec
        out.append({"id": int(p[0]), "lat": float(p[1]), "lon": float(p[2]), "depth": float(p[3]), "ot": ot,
                    "ex": float(p[7]), "ey": float(p[8]), "ez": float(p[9]), "nccp": int(p[17]), "nccs": int(p[18]),
                    "nctp": int(p[19]), "ncts": int(p[20]), "rcc": float(p[21]), "rct": float(p[22]), "cid": int(p[23])})
    return out


def choose_damp(tag, model=(S.MODEL_TOP, S.MODEL_VP)):
    trials = []
    for d in S.DAMP_CHOICES:
        r = run_hypodd(os.path.join(RUNS, f"{tag}_damp{d}"), d, model)
        trials.append((d, r))
        print(tag, "damp", d, r["cnd_last"], r["iterations"][-1] if r["iterations"] else None, flush=True)
        if r["cnd_last"] is not None and r["cnd_last"] <= S.MAX_COND:
            return d, trials
    return S.DAMP_CHOICES[-1], trials


def main_run():
    d, trials = choose_damp("main")
    src = os.path.join(RUNS, f"main_damp{d}")
    if os.path.exists(os.path.join(RUNS, "main")):
        shutil.rmtree(os.path.join(RUNS, "main"))
    shutil.copytree(src, os.path.join(RUNS, "main"))
    json.dump({"damp": d, "trials": [(t, r) for t, r in trials]}, open("data/reloc_main_run.json", "w", newline="\n"),
              indent=1)
    print("chosen damp", d)


def resample():
    info = json.load(open("data/reloc_main_run.json"))
    damp = info["damp"]
    base = os.path.join(RUNS, "base")
    ct, cc_ = read_dt(os.path.join(base, "dt.ct")), read_dt(os.path.join(base, "dt.cc"))
    counts = defaultdict(int)
    for pairs in (ct, cc_):
        for *_x, obs in pairs:
            for o in obs:
                counts[o[0]] += 1
    total = sum(counts.values())
    pre = sorted(s for s, n in counts.items() if n / total >= S.JACKKNIFE_MIN_FRACTION)
    busiest = [s for s, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[:S.JACKKNIFE_TOP]]
    drops = [(f"jack_{s}", {s}) for s in sorted(set(pre) | set(busiest))] + [("jack_offshore", set(S.OFFSHORE_SOUTH))]
    res = {"damp": damp, "stations_above_fraction": pre, "jackknife": {k: sorted(v) for k, v in drops}, "runs": {}}
    for tag, drop in drops:
        run = os.path.join(RUNS, tag)
        os.makedirs(run, exist_ok=True)
        write_dt(os.path.join(run, "dt.ct.in"), [(a, b, o, [x for x in obs if x[0] not in drop]) for a, b, o, obs in ct], False)
        write_dt(os.path.join(run, "dt.cc.in"), [(a, b, o, [x for x in obs if x[0] not in drop]) for a, b, o, obs in cc_], True)
        r = run_hypodd(run, damp, dtct=os.path.join(run, "dt.ct.in"), dtcc=os.path.join(run, "dt.cc.in"))
        res["runs"][tag] = r
        print("jackknife", tag, r["cnd_last"], flush=True)
        json.dump(res, open("data/reloc_resample_runs.json", "w", newline="\n"), indent=1)
    rng = random.Random(S.SEED)
    keys = sorted({(a, b) for a, b, *_ in ct} | {(a, b) for a, b, *_ in cc_})
    ctd = {(p[0], p[1]): p for p in ct}
    ccd = {(p[0], p[1]): p for p in cc_}
    for k in range(S.N_BOOTSTRAP):
        draw = [keys[rng.randrange(len(keys))] for _ in keys]
        run = os.path.join(RUNS, f"boot_{k:02d}")
        os.makedirs(run, exist_ok=True)
        write_dt(os.path.join(run, "dt.ct.in"), [ctd[d] for d in draw if d in ctd], False)
        write_dt(os.path.join(run, "dt.cc.in"), [ccd[d] for d in draw if d in ccd], True)
        r = run_hypodd(run, damp, dtct=os.path.join(run, "dt.ct.in"), dtcc=os.path.join(run, "dt.cc.in"))
        res["runs"][f"boot_{k:02d}"] = r
        print("bootstrap", k, r["cnd_last"], flush=True)
        json.dump(res, open("data/reloc_resample_runs.json", "w", newline="\n"), indent=1)
    d2, trials2 = choose_damp("model2", (S.MODEL2_TOP, S.MODEL2_VP))
    if os.path.exists(os.path.join(RUNS, "model2")):
        shutil.rmtree(os.path.join(RUNS, "model2"))
    shutil.copytree(os.path.join(RUNS, f"model2_damp{d2}"), os.path.join(RUNS, "model2"))
    res["model2_damp"] = d2
    # not pre-registered: smooth-gradient version of the primary model (no sharp 5.5 and 16 km interfaces)
    d3, trials3 = choose_damp("model3", (S.MODEL3_TOP, S.MODEL3_VP))
    if os.path.exists(os.path.join(RUNS, "model3")):
        shutil.rmtree(os.path.join(RUNS, "model3"))
    shutil.copytree(os.path.join(RUNS, f"model3_damp{d3}"), os.path.join(RUNS, "model3"))
    res["model3_damp"] = d3
    json.dump(res, open("data/reloc_resample_runs.json", "w", newline="\n"), indent=1)


# ----------------------------------------------------------------------------- layered travel times
def tt_layered(top, vp, zs, dist, elev=0.0):
    """First-arrival time (s) from depth zs (km) to a surface station at epicentral distance dist (km).

    Direct ray by bisection on the ray parameter plus head waves along every deeper interface.
    The station elevation (km) adds a vertical leg in the top layer."""
    top = list(top); vp = list(vp)
    # treat the elevation as extra thickness of the first layer
    ztop = [0.0] + [t + elev for t in top[1:]]
    zs = zs + elev
    k = max(i for i in range(len(ztop)) if ztop[i] <= zs)
    th = [ztop[i + 1] - ztop[i] for i in range(k)] + [zs - ztop[k]]
    vv = vp[:k + 1]
    best = math.inf
    vmax = max(vv)
    lo, hi = 0.0, (1.0 / vmax) * (1 - 1e-12)

    def X(p):
        return sum(h * p * v / math.sqrt(1 - (p * v) ** 2) for h, v in zip(th, vv))
    if dist == 0:
        best = sum(h / v for h, v in zip(th, vv))
    else:
        if X(hi) < dist:
            pass   # direct ray cannot reach (only head waves)
        else:
            for _ in range(100):
                mid = 0.5 * (lo + hi)
                if X(mid) < dist:
                    lo = mid
                else:
                    hi = mid
            p = 0.5 * (lo + hi)
            best = sum(h / (v * math.sqrt(1 - (p * v) ** 2)) for h, v in zip(th, vv))
    for m in range(k + 1, len(vp)):
        vn = vp[m]
        if vn <= max(vp[:m]):
            continue
        down = [(ztop[k + 1] - zs, vp[k])] + [(ztop[i + 1] - ztop[i], vp[i]) for i in range(k + 1, m)]
        up = [(ztop[i + 1] - ztop[i], vp[i]) for i in range(m)]
        legs = down + up
        xs = sum(h * (v / vn) / math.sqrt(1 - (v / vn) ** 2) for h, v in legs)
        if xs > dist:
            continue
        best = min(best, dist / vn + sum(h * math.sqrt(1 / v ** 2 - 1 / vn ** 2) for h, v in legs))
    return best


def synthetic():
    synthetic_runs("synthetic", (S.MODEL_TOP, S.MODEL_VP))            # pre-registered
    synthetic_runs("synthetic_modelerror", (S.MODEL2_TOP, S.MODEL2_VP))   # not pre-registered


def synthetic_runs(prefix, gen_model, noise_by_phase=None):
    """Synthetic recovery: true hypocentres on each nodal plane; same pairs, stations and phases.

    Data are generated with gen_model and always inverted with the primary model."""
    main_res = json.load(open("data/reloc_main_run.json"))
    damp = main_res["damp"]
    noise = json.load(open("data/reloc_noise.json"))     # RMS of final ct and cc residuals (s), from analyze
    nz = noise_by_phase or {"ctP": noise["ct"], "ctS": noise["ct"], "ccP": noise["cc"], "ccS": noise["cc"]}
    base = os.path.join(RUNS, "base")
    ev = {e["id"]: e for e in events()}
    sta = station_table()
    lat0 = np.mean([float(e["latitude"]) for e in ev.values()])
    lon0 = np.mean([float(e["longitude"]) for e in ev.values()])
    z0 = np.mean([float(e["depth_km"]) for e in ev.values()])
    kx = 111.195 * math.cos(math.radians(lat0))
    ct, cc_ = read_dt(os.path.join(base, "dt.ct")), read_dt(os.path.join(base, "dt.cc"))
    out = {}
    for name, (strike, dip) in S.NODAL_PLANES.items():
        phi = math.radians(strike + 90)
        n = np.array([math.sin(math.radians(dip)) * math.sin(phi), math.sin(math.radians(dip)) * math.cos(phi),
                      math.cos(math.radians(dip))])
        true = {}
        for i, e in ev.items():
            x = np.array([(float(e["longitude"]) - lon0) * kx, (float(e["latitude"]) - lat0) * 111.195,
                          -(float(e["depth_km"]) - z0)])
            x = x - (x @ n) * n
            true[i] = (lat0 + x[1] / 111.195, lon0 + x[0] / kx, z0 - x[2])
        rng = np.random.default_rng(S.SEED)
        cache = {}

        def T(i, s, ph):
            key = (i, s, ph)
            if key not in cache:
                la, lo, z = true[i]
                sla, slo, sel = sta[s]
                d = math.hypot((sla - la) * 111.195, (slo - lo) * kx)
                t = tt_layered(gen_model[0], gen_model[1], z, d, sel / 1000.0)
                cache[key] = t * (S.VPVS if ph == "S" else 1.0)
            return cache[key]
        sct = [(a, b, o, [(s, T(a, s, ph) + rng.normal(0, nz["ct" + ph] / math.sqrt(2)),
                           T(b, s, ph) + rng.normal(0, nz["ct" + ph] / math.sqrt(2)), w, ph) for s, _x, _y, w, ph in obs])
               for a, b, o, obs in ct]
        scc = [(a, b, o, [(s, T(a, s, ph) - T(b, s, ph) + rng.normal(0, nz["cc" + ph]), None, w, ph)
                          for s, _x, _y, w, ph in obs]) for a, b, o, obs in cc_]
        run = os.path.join(RUNS, f"{prefix}_{name}")
        os.makedirs(run, exist_ok=True)
        write_dt(os.path.join(run, "dt.ct.in"), sct, False)
        write_dt(os.path.join(run, "dt.cc.in"), scc, True)
        r = run_hypodd(run, damp, dtct=os.path.join(run, "dt.ct.in"), dtcc=os.path.join(run, "dt.cc.in"))
        json.dump({str(k): v for k, v in true.items()}, open(os.path.join(run, "true.json"), "w"), indent=0)
        out[name] = r
        print(prefix, name, r["cnd_last"], flush=True)
    json.dump(out, open(f"data/reloc_{prefix}_runs.json", "w", newline="\n"), indent=1)


def extra():
    """Post hoc checks requested in review (not pre-registered)."""
    out = {}
    base = os.path.join(RUNS, "base")
    # 1. damping sensitivity of the plane (the rule picks 150)
    for d in (20, 40, 70, 100, 150, 300):
        out[f"damp_{d}"] = run_hypodd(os.path.join(RUNS, f"dampscan_{d}"), d)
        print("damp", d, out[f"damp_{d}"]["cnd_last"], flush=True)
    # 2. mainshock without its S picks
    ms = int(S.MAINSHOCK_ID[2:])
    ct = read_dt(os.path.join(base, "dt.ct"))
    ct2 = [(a, b, o, [x for x in obs if not (ms in (a, b) and x[4] == "S")]) for a, b, o, obs in ct]
    run = os.path.join(RUNS, "extra_ms_noS")
    os.makedirs(run, exist_ok=True)
    write_dt(os.path.join(run, "dt.ct.in"), ct2, False)
    out["mainshock_no_S"] = run_hypodd(run, json.load(open("data/reloc_main_run.json"))["damp"], dtct=os.path.join(run, "dt.ct.in"))
    print("ms no S", out["mainshock_no_S"]["cnd_last"], flush=True)
    # 3. synthetic recovery at the independently measured residual level (robust sigma = 1.4826 x median |res|)
    rr = json.load(open("reloc_results.json"))["residuals_relocated"]
    nz = {k: 1.4826 * v["median_abs_ms"] / 1000.0 for k, v in rr.items()}
    out["realnoise_sigma_s"] = nz
    synthetic_runs("synthetic_realnoise", (S.MODEL_TOP, S.MODEL_VP), nz)
    json.dump(out, open("data/reloc_extra_runs.json", "w", newline="\n"), indent=1)


def converge():
    """Post hoc: damping 150 and 300 with three times as many iterations per set."""
    sets = [(3 * st[0],) + tuple(st[1:]) for st in S.HYPODD_SETS]
    out = {}
    for d in (150, 300):
        out[str(d)] = run_hypodd(os.path.join(RUNS, f"converge_{d}"), d, sets=sets)
        print("converge", d, out[str(d)]["cnd_last"], out[str(d)]["iterations"][-1], flush=True)
    json.dump(out, open("data/reloc_converge_runs.json", "w", newline="\n"), indent=1)


if __name__ == "__main__":
    {"prep": prep, "cc": cc, "main": main_run, "resample": resample, "synthetic": synthetic, "extra": extra,
     "converge": converge}[sys.argv[1]]()
