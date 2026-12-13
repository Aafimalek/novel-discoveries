"""Plane fits, replicates, synthetic recovery and the pre-registered decision rule (Part B).

python reloc_analyze.py noise     # data/reloc_noise.json from the main run (needed by the synthetic test)
python reloc_analyze.py all       # data/relocated.csv, data/reloc_replicates.json, reloc_results.json
"""
import csv, glob, json, math, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
import config_seq as S
import reloc as R


def enu(rows, ref):
    lat0, lon0, z0 = ref
    kx = 111.195 * math.cos(math.radians(lat0))
    return np.array([[(r["lon"] - lon0) * kx, (r["lat"] - lat0) * 111.195, -(r["depth"] - z0)] for r in rows])


def plane_from_normal(n):
    n = n / np.linalg.norm(n)
    if n[2] < 0:
        n = -n
    dip = math.degrees(math.acos(min(1.0, n[2])))
    dipdir = math.degrees(math.atan2(n[0], n[1])) % 360
    return (dipdir - 90) % 360, dip


def normal_from_plane(strike, dip):
    phi, d = math.radians(strike + 90), math.radians(dip)
    return np.array([math.sin(d) * math.sin(phi), math.sin(d) * math.cos(phi), math.cos(d)])


def angle(n1, n2):
    return math.degrees(math.acos(min(1.0, abs(float(n1 @ n2)) / (np.linalg.norm(n1) * np.linalg.norm(n2)))))


def fit_plane(X, robust=True):
    """Orthogonal-regression plane; optional Tukey-bisquare refit on orthogonal distances."""
    w = np.ones(len(X))
    for it in range(30 if robust else 1):
        c = (w[:, None] * X).sum(0) / w.sum()
        Y = (X - c) * np.sqrt(w)[:, None]
        U, s, Vt = np.linalg.svd(Y, full_matrices=False)
        n = Vt[2]
        if not robust:
            break
        d = (X - c) @ n
        mad = np.median(np.abs(d - np.median(d))) or 1e-9
        u = d / (4.685 * 1.4826 * mad)
        w_new = np.where(np.abs(u) < 1, (1 - u ** 2) ** 2, 0.0)
        if np.allclose(w_new, w, atol=1e-6):
            break
        w = w_new
    ev = np.sort((s ** 2) / max(w.sum() - 1, 1))[::-1]
    if n[2] < 0:
        n = -n                                    # upward normal: positive distances lie above the plane
    strike, dip = plane_from_normal(n)
    return {"normal": n.tolist(), "strike": strike, "dip": dip, "centroid": c.tolist(),
            "eig": ev.tolist(), "planarity": float(ev[2] / ev[1]),
            "rms_orth_km": float(np.sqrt(np.average(((X - c) @ n) ** 2, weights=np.maximum(w, 1e-12)))),
            "n": int(len(X)), "n_weighted": float(w.sum())}


def nodal_normals():
    return {k: normal_from_plane(*v) for k, v in S.NODAL_PLANES.items()}


def classify(fit):
    nn = nodal_normals()
    a = {k: angle(np.array(fit["normal"]), v) for k, v in nn.items()}
    closest = min(a, key=a.get)
    return a, closest


def aftershock_rows(rel, events_meta):
    ms = int(S.MAINSHOCK_ID[2:])
    t_ms = R.iso_parse(S.MAINSHOCK_TIME)
    return [r for r in rel if r["id"] != ms and events_meta[r["id"]]["ot"] > t_ms]


def main_cluster(rel):
    """HypoDD relocates each linked cluster separately; keep the largest (PLAN deviation 1)."""
    if not rel:
        return rel
    cid = max(set(r["cid"] for r in rel), key=lambda c: sum(1 for r in rel if r["cid"] == c))
    return [r for r in rel if r["cid"] == cid]


def analyse_run(run, events_meta, ref):
    rel = main_cluster(R.read_reloc(run))
    if len(rel) < 10:
        return None
    a = aftershock_rows(rel, events_meta)
    X = enu(a, ref)
    fit = fit_plane(X)
    ang, closest = classify(fit)
    fit.update({"angles": ang, "closest": closest, "n_relocated": len(rel)})
    return fit


def residual_stats(pos, shift):
    """Residuals of all committed differential times for hypocentres pos[id] = (lat, lon, depth)
    and origin-time shifts shift[id] (s), with the 1D model of config_seq."""
    sta = R.station_table()
    lat0 = S.MAINSHOCK_LAT
    kx = 111.195 * math.cos(math.radians(lat0))
    cache = {}

    def T(i, s, ph):
        key = (i, s)
        if key not in cache:
            la, lo, z = pos[i]
            sla, slo, sel = sta[s]
            d = math.hypot((sla - la) * 111.195, (slo - lo) * 111.195 * math.cos(math.radians((sla + la) / 2)))
            cache[key] = R.tt_layered(S.MODEL_TOP, S.MODEL_VP, z, d, sel / 1000.0)
        return cache[key] * (S.VPVS if ph == "S" else 1.0)
    out = {}
    for kind in ("ct", "cc"):
        res = {"P": [], "S": []}
        for a, b, otc, obs in R.read_dt(os.path.join(R.RUNS, "base", f"dt.{kind}")):
            if a not in pos or b not in pos:
                continue
            for s, x, y, w, ph in obs:
                dt = (x - y) if kind == "ct" else x
                res[ph].append(dt - (shift[a] + T(a, s, ph) - shift[b] - T(b, s, ph)))
        for ph, v in res.items():
            v = np.array(v)
            out[f"{kind}{ph}"] = {"n": int(len(v)), "median_abs_ms": float(np.median(np.abs(v)) * 1000),
                                  "rms_ms": float(np.sqrt(np.mean(v ** 2)) * 1000)}
    return out


def noise():
    t = R.iteration_table(os.path.join(R.RUNS, "main"))[-1]
    out = {"ct": t["rmsct_ms"] / 1000.0, "cc": t["rmscc_ms"] / 1000.0, "source": "runs/main last iteration"}
    json.dump(out, open("data/reloc_noise.json", "w", newline="\n"), indent=1)
    print(out)


def main():
    ev = {e["id"]: e for e in R.events()}
    rel_all = R.read_reloc(os.path.join(R.RUNS, "main"))
    rel = main_cluster(rel_all)
    ref = (np.mean([r["lat"] for r in rel]), np.mean([r["lon"] for r in rel]), np.mean([r["depth"] for r in rel]))
    # relocated catalogue
    with open("data/relocated.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["event_id", "origin_time", "ot_reloc_minus_ot_cat_s", "mag", "lat", "lon", "depth_km", "cat_lat", "cat_lon", "cat_depth_km",
                    "nccp", "nccs", "nctp", "ncts", "rcc_s", "rct_s", "cluster"])
        for r in sorted(rel_all, key=lambda r: ev[r["id"]]["ot"]):
            e = ev[r["id"]]
            w.writerow([e["event_id"], e["origin_time"], f"{r['ot'] - e['ot']:.4f}", e["mag"], f"{r['lat']:.6f}", f"{r['lon']:.6f}", f"{r['depth']:.3f}",
                        e["latitude"], e["longitude"], e["depth_km"], r["nccp"], r["nccs"], r["nctp"], r["ncts"],
                        r["rcc"], r["rct"], r["cid"]])
    main_fit = analyse_run(os.path.join(R.RUNS, "main"), ev, ref)
    reps = {}
    for run in sorted(glob.glob(os.path.join(R.RUNS, "jack_*")) + glob.glob(os.path.join(R.RUNS, "boot_*"))):
        f = analyse_run(run, ev, ref)
        if f:
            reps[os.path.basename(run)] = {k: f[k] for k in ("strike", "dip", "normal", "planarity", "angles", "closest", "n")}
    m2 = analyse_run(os.path.join(R.RUNS, "model2"), ev, ref) if os.path.exists(os.path.join(R.RUNS, "model2")) else None
    m3 = analyse_run(os.path.join(R.RUNS, "model3"), ev, ref) if os.path.exists(os.path.join(R.RUNS, "model3")) else None
    synth = {}
    for prefix in ("synthetic", "synthetic_modelerror"):
        syn = {}
        for name in S.NODAL_PLANES:
            run = os.path.join(R.RUNS, f"{prefix}_{name}")
            if not os.path.exists(os.path.join(run, "hypoDD.reloc")):
                continue
            f = analyse_run(run, ev, ref)
            true_n = normal_from_plane(*S.NODAL_PLANES[name])
            syn[name] = {"strike": f["strike"], "dip": f["dip"], "planarity": f["planarity"], "angles": f["angles"],
                         "closest": f["closest"], "angle_to_true": angle(np.array(f["normal"]), true_n),
                         "recovered": f["closest"] == name and angle(np.array(f["normal"]), true_n) <= S.ANGLE_MAX}
        synth[prefix] = syn
    syn = synth["synthetic"]
    unweighted = fit_plane(enu(aftershock_rows(rel, ev), ref), robust=False)
    # bootstrap scatter of individual events, relative to each run's own centroid
    pos = {}
    for run in sorted(glob.glob(os.path.join(R.RUNS, "boot_*"))):
        rr = main_cluster(R.read_reloc(run))
        if not rr:
            continue
        X = enu(rr, ref)
        X = X - X.mean(0)
        for r, x in zip(rr, X):
            pos.setdefault(r["id"], []).append(x)
    spread = np.array([np.std(np.array(v), axis=0) for v in pos.values() if len(v) >= 10])
    # mainshock and M3.2 positions relative to the aftershock plane
    ms_id, m32_id = int(S.MAINSHOCK_ID[2:]), 41365223
    Xall = enu(rel, ref)
    idx = {r["id"]: i for i, r in enumerate(rel)}
    n = np.array(main_fit["normal"]); c = np.array(main_fit["centroid"])
    special = {}
    for name, i in (("mainshock", ms_id), ("M3.2_foreshock", m32_id)):
        if i in idx:
            x = Xall[idx[i]]
            special[name] = {"enu_km": x.tolist(), "orthogonal_distance_km": float((x - c) @ n),
                             "lat": rel[idx[i]]["lat"], "lon": rel[idx[i]]["lon"], "depth": rel[idx[i]]["depth"]}
    if ms_id in idx and m32_id in idx:
        special["mainshock_to_M3.2_km"] = float(np.linalg.norm(Xall[idx[ms_id]] - Xall[idx[m32_id]]))
    # the same quantities in every jackknife and bootstrap replicate
    repq = {"mainshock_orthogonal_km": [], "M3.2_orthogonal_km": [], "mainshock_to_M3.2_km": []}
    for run in sorted(glob.glob(os.path.join(R.RUNS, "jack_*")) + glob.glob(os.path.join(R.RUNS, "boot_*"))):
        rr = main_cluster(R.read_reloc(run)); ids = {r["id"]: r for r in rr}
        if ms_id not in ids or m32_id not in ids:
            continue
        fr = fit_plane(enu(aftershock_rows(rr, ev), ref))
        nr, cr = np.array(fr["normal"]), np.array(fr["centroid"])
        xm, x3 = enu([ids[ms_id]], ref)[0], enu([ids[m32_id]], ref)[0]
        repq["mainshock_orthogonal_km"].append(float((xm - cr) @ nr))
        repq["M3.2_orthogonal_km"].append(float((x3 - cr) @ nr))
        repq["mainshock_to_M3.2_km"].append(float(np.linalg.norm(xm - x3)))
    special["replicates"] = {k: {"n": len(v), "median": float(np.median(v)), "p2.5": float(np.percentile(v, 2.5)),
                                 "p97.5": float(np.percentile(v, 97.5))} for k, v in repq.items() if v}
    # decision rule
    rep_closest = [v["closest"] for v in reps.values()]
    agree = {k: rep_closest.count(k) / len(rep_closest) for k in S.NODAL_PLANES} if rep_closest else {}
    sel = main_fit["closest"]
    conditions = {
        "synthetic_discriminates": bool(syn) and all(v["recovered"] for v in syn.values()) and len(syn) == len(S.NODAL_PLANES),
        "planarity_ok": main_fit["planarity"] <= S.PLANARITY_MAX and unweighted["planarity"] <= S.PLANARITY_MAX,
        "angle_ok": main_fit["angles"][sel] <= S.ANGLE_MAX,
        "replicates_agree": agree.get(sel, 0) >= S.REPLICATE_AGREEMENT,
        "model2_agrees": m2 is not None and m2["closest"] == sel,
    }
    decision = sel if all(conditions.values()) else "cannot discriminate"
    exploratory = None
    if decision == "cannot discriminate" and "mainshock" in special:
        m = np.array(special["mainshock"]["enu_km"])
        a_rows = aftershock_rows(rel, ev)
        Xa = enu(a_rows, ref)
        near = Xa[np.hypot(Xa[:, 0] - m[0], Xa[:, 1] - m[1]) <= 2.0]
        if len(near) >= 10:
            fe = fit_plane(near)
            exploratory = {"label": "exploratory (PLAN deviation 8)", "n": len(near), "strike": fe["strike"], "dip": fe["dip"],
                           "planarity": fe["planarity"], "angles": classify(fe)[0], "closest": classify(fe)[1]}

    def depth_hist(rows):
        d = np.array([r["depth"] for r in rows])
        edges = np.arange(8.0, 20.01, 0.5)
        h, _ = np.histogram(d, edges)
        return {"edges_km": edges.tolist(), "counts": h.tolist(),
                "within_0.5km_of_16": int(np.sum(np.abs(d - 16.0) <= 0.5)),
                "within_0.5km_of_5.5": int(np.sum(np.abs(d - 5.5) <= 0.5)), "n": int(len(d))}
    depth_checks = {"main": depth_hist(rel)}
    if os.path.exists(os.path.join(R.RUNS, "model3")):
        depth_checks["model3"] = depth_hist(main_cluster(R.read_reloc(os.path.join(R.RUNS, "model3"))))
    other_mt = {k: [angle(np.array(main_fit["normal"]), normal_from_plane(*p)) for p in v]
                for k, v in S.NODAL_PLANES_OTHER.items()}
    ids = [r["id"] for r in rel_all]
    res_init = residual_stats({i: (float(ev[i]["latitude"]), float(ev[i]["longitude"]), float(ev[i]["depth_km"])) for i in ids},
                              {i: 0.0 for i in ids})
    res_final = residual_stats({r["id"]: (r["lat"], r["lon"], r["depth"]) for r in rel_all},
                               {r["id"]: r["ot"] - ev[r["id"]]["ot"] for r in rel_all})
    main_info = json.load(open("data/reloc_main_run.json"))
    it = R.iteration_table(os.path.join(R.RUNS, "main"))
    results = {
        "events_input": len(ev), "events_relocated": len(rel_all), "main_cluster_events": len(rel),
        "other_cluster_events": sorted(f"ci{r['id']}" for r in rel_all if r not in rel),
        "aftershocks_in_fit": main_fit["n"],
        "damp": main_info["damp"], "cnd_last": main_info["trials"][-1][1]["cnd_last"],
        "rms_first_iteration_ms": {"ct": it[0]["rmsct_ms"], "cc": it[0]["rmscc_ms"]},
        "rms_last_iteration_ms": {"ct": it[-1]["rmsct_ms"], "cc": it[-1]["rmscc_ms"]},
        "reference_point": {"lat": ref[0], "lon": ref[1], "depth": ref[2]},
        "residuals_catalogue_locations": res_init, "residuals_relocated": res_final,
        "main_fit": main_fit, "planarity_unweighted": unweighted["planarity"],
        "unweighted_fit": {k: unweighted[k] for k in ("strike", "dip", "planarity", "rms_orth_km")},
        "model2_fit": m2, "synthetic": syn,
        "not_preregistered": {"model3_gradient_fit": m3, "synthetic_modelerror": synth["synthetic_modelerror"],
                              "depth_checks": depth_checks, "exploratory_near_mainshock": exploratory},
        "replicates": {"n": len(reps), "fraction_closest": agree,
                       "strike_range": [min(v["strike"] for v in reps.values()), max(v["strike"] for v in reps.values())] if reps else None,
                       "dip_range": [min(v["dip"] for v in reps.values()), max(v["dip"] for v in reps.values())] if reps else None},
        "bootstrap_event_spread_km_median": np.median(spread, axis=0).tolist() if len(spread) else None,
        "cloud_sqrt_eigen_km": [math.sqrt(x) for x in main_fit["eig"]],
        "special_events": special,
        "angles_to_other_mechanisms": other_mt,
        "conditions": conditions, "decision": decision,
        "nodal_planes": S.NODAL_PLANES,
    }
    # post hoc checks requested in review (not pre-registered)
    post = {"replicates_within_25deg_of_NP_NE": sum(1 for v in reps.values() if v["angles"]["NP_NE"] <= S.ANGLE_MAX),
            "replicates_angle_to_NP_NE_range": [min(v["angles"]["NP_NE"] for v in reps.values()),
                                                max(v["angles"]["NP_NE"] for v in reps.values())]}
    post["damping_sensitivity"] = {}
    for d in (20, 40, 70, 100, 150, 300):
        tag = os.path.join(R.RUNS, f"dampscan_{d}")
        f = analyse_run(tag, ev, ref) if os.path.exists(os.path.join(tag, "hypoDD.reloc")) else None
        if f:
            post["damping_sensitivity"][str(d)] = {k: f[k] for k in ("strike", "dip", "planarity", "angles", "closest")}
    post["convergence_3x_iterations"] = {}
    for d in (150, 300):
        tag = os.path.join(R.RUNS, f"converge_{d}")
        f = analyse_run(tag, ev, ref) if os.path.exists(os.path.join(tag, "hypoDD.reloc")) else None
        if f:
            post["convergence_3x_iterations"][str(d)] = {k: f[k] for k in ("strike", "dip", "planarity", "angles", "closest")}
    run = os.path.join(R.RUNS, "extra_ms_noS")
    if os.path.exists(os.path.join(run, "hypoDD.reloc")):
        rr = main_cluster(R.read_reloc(run)); ids = {r["id"]: r for r in rr}
        fr = fit_plane(enu(aftershock_rows(rr, ev), ref))
        xm, x3 = enu([ids[ms_id]], ref)[0], enu([ids[m32_id]], ref)[0]
        post["mainshock_without_S_picks"] = {
            "orthogonal_km": float((xm - np.array(fr["centroid"])) @ np.array(fr["normal"])),
            "to_M3.2_km": float(np.linalg.norm(xm - x3)), "depth": ids[ms_id]["depth"],
            "ot_shift_s": ids[ms_id]["ot"] - ev[ms_id]["ot"]}
    syn_rn = {}
    for name in S.NODAL_PLANES:
        run = os.path.join(R.RUNS, f"synthetic_realnoise_{name}")
        if os.path.exists(os.path.join(run, "hypoDD.reloc")):
            f = analyse_run(run, ev, ref)
            tn = normal_from_plane(*S.NODAL_PLANES[name])
            syn_rn[name] = {"strike": f["strike"], "dip": f["dip"], "angle_to_true": angle(np.array(f["normal"]), tn),
                            "closest": f["closest"], "planarity": f["planarity"]}
    post["synthetic_realnoise"] = syn_rn
    if os.path.exists("data/reloc_extra_runs.json"):
        post["realnoise_sigma_s"] = json.load(open("data/reloc_extra_runs.json")).get("realnoise_sigma_s")
    sh = [r["ot"] - ev[r["id"]]["ot"] for r in rel]
    post["mainshock_ot_shift_percentile"] = float(np.mean(np.array(sh) < (special["mainshock"] and
                                                  [r for r in rel if r["id"] == ms_id][0]["ot"] - ev[ms_id]["ot"])) * 100)
    results["not_preregistered"]["post_hoc"] = post
    json.dump(results, open("reloc_results.json", "w", newline="\n"), indent=1)
    print("post hoc", json.dumps(post, indent=1))
    json.dump(reps, open("data/reloc_replicates.json", "w", newline="\n"), indent=1)
    json.dump(results, open("reloc_results.json", "w", newline="\n"), indent=1)
    print(json.dumps({k: results[k] for k in ("events_relocated", "aftershocks_in_fit", "damp", "rms_first_iteration_ms",
                                              "rms_last_iteration_ms", "conditions", "decision")}, indent=1))
    print("main fit", {k: main_fit[k] for k in ("strike", "dip", "planarity", "angles", "closest", "rms_orth_km")})
    print("model2", m2 and {k: m2[k] for k in ("strike", "dip", "closest")}, "| replicates", results["replicates"])
    print("synthetic", syn)
    print("spread", results["bootstrap_event_spread_km_median"], "cloud", results["cloud_sqrt_eigen_km"])
    print("special", special)


if __name__ == "__main__":
    {"noise": noise, "all": main}[sys.argv[1]]()
