"""Figures for the aftershock scan and the relocation."""
import csv, json, math, os, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
sys.path.insert(0, os.path.dirname(HERE))
import config_seq as S
from analyze import ts
from aftershock_analyze import in_volume

T_MS = ts(S.MAINSHOCK_TIME)


def fig_aftershocks():
    A0, A1 = ts(S.WINDOW_A[0]), ts(S.WINDOW_A[1])
    det = [r for r in csv.DictReader(open("data/as_detections.csv"))
           if r["direction"] == "forward" and r["k"] == "9.0" and A0 <= ts(r["origin_time"]) < A1 and r["magnitude"] != ""]
    cat = [r for r in csv.DictReader(open("data/comcat_sequence.csv")) if in_volume(r) and A0 <= ts(r["time"]) < A1]
    res = json.load(open("aftershock_results.json"))
    fig, ax = plt.subplots(2, 1, figsize=(9, 6.5), sharex=True, constrained_layout=True)
    td = np.array([(ts(r["origin_time"]) - T_MS) / 86400 for r in det]); md = np.array([float(r["magnitude"]) for r in det])
    tc = np.array([(ts(r["time"]) - T_MS) / 86400 for r in cat]); mc = np.array([float(r["mag"]) for r in cat])
    ax[0].scatter(td, md, s=8, facecolor="none", edgecolor="#1f6feb", lw=0.6, label=f"Template-matching detections ({len(td)})")
    ax[0].scatter(tc, mc, s=14, marker="x", color="#cf222e", lw=0.8, label=f"ComCat, same volume ({len(tc)})")
    ax[0].set_xscale("log"); ax[0].set_ylabel("Magnitude"); ax[0].legend(fontsize=8, frameon=False, loc="upper right")
    ax[0].set_title("Detections by source-volume templates (not relocated) and ComCat events in the volume, 1 h to 13.2 days",
                    fontsize=10)
    for t, lab, col in ((np.sort(td), "Detections", "#1f6feb"), (np.sort(tc), "ComCat", "#cf222e")):
        ax[1].step(t, np.arange(1, len(t) + 1), where="post", color=col, label=lab)
    om = res["A5_omori"]["detections_m_ge_mc"]
    if "p" in om:
        mcd = res["A4_mc_b"]["detections"]["mc"]
        t = np.logspace(np.log10(om["fit_interval_days"][0]), np.log10(om["fit_interval_days"][1]), 200)
        K, c, p = om["K"], om["c_days"], om["p"]
        t0 = om["fit_interval_days"][0]
        cum = K * (((t + c) ** (1 - p) - (t0 + c) ** (1 - p)) / (1 - p))
        sel = np.sort(td[md >= mcd])
        ax[1].step(sel, np.arange(1, len(sel) + 1), where="post", color="#1f6feb", ls=":", label=f"Detections M ≥ {mcd}")
        ax[1].plot(t, cum, color="0.3", lw=1, label=f"Omori–Utsu fit, p = {p:.2f}")
    ax[1].set_xscale("log"); ax[1].set_xlabel("Days after the mainshock"); ax[1].set_ylabel("Cumulative count")
    ax[1].legend(fontsize=8, frameon=False, loc="upper left")
    fig.savefig("fig_aftershocks.png", dpi=150)


def fig_relocation():
    """Cross-sections along azimuth 40 deg: catalogue locations and relocations at three dampings."""
    res = json.load(open("reloc_results.json"))
    ref = res["reference_point"]
    kx = 111.195 * math.cos(math.radians(ref["lat"]))
    az = math.radians(40.0)
    u = np.array([math.sin(az), math.cos(az)])
    cat = {int(r["event_id"][2:]): r for r in csv.DictReader(open("data/relocated.csv"))}
    ms_id = int(S.MAINSHOCK_ID[2:])

    def read(path):
        rows = [l.split() for l in open(path)]
        cid = max(set(r[23] for r in rows), key=lambda c: sum(1 for r in rows if r[23] == c))
        return {int(r[0]): (float(r[1]), float(r[2]), float(r[3])) for r in rows if r[23] == cid}
    from collections import Counter
    main_cid = Counter(r["cluster"] for r in cat.values()).most_common(1)[0][0]
    sets = [("Catalogue locations", {i: (float(r["cat_lat"]), float(r["cat_lon"]), float(r["cat_depth_km"]))
                                     for i, r in cat.items() if r["cluster"] == main_cid}),
            ("HypoDD, damping 20 (superseded)", read("data/hypodd/damping_20/hypoDD.reloc")),
            ("HypoDD, damping 150 (pre-registered rule)", read("data/hypodd/main/hypoDD.reloc")),
            ("HypoDD, damping 300", read("data/hypodd/damping_300/hypoDD.reloc"))]
    fig, axes = plt.subplots(1, 4, figsize=(15, 4.4), sharey=True, constrained_layout=True)
    for ax, (title, pos) in zip(axes, sets):
        pts = {i: np.array([(lo - ref["lon"]) * kx, (la - ref["lat"]) * 111.195, z]) for i, (la, lo, z) in pos.items()}
        for i, x in pts.items():
            t = ts(cat[i]["origin_time"]) if i in cat else None
            if i == ms_id:
                continue
            col = "#bf8700" if t is not None and t < T_MS else "#1f6feb"
            ax.scatter(x[:2] @ u, x[2], s=8 if col == "#1f6feb" else 20, color=col, alpha=0.7)
        if ms_id in pts:
            m = pts[ms_id]; s0 = m[:2] @ u
            ax.scatter(s0, m[2], s=200, marker="*", color="#cf222e", zorder=5)
            xs = np.linspace(-3, 3, 2)
            for name, (stk, dip) in S.NODAL_PLANES.items():
                app = math.degrees(math.atan(math.tan(math.radians(dip)) * math.cos(math.radians(stk + 90) - az)))
                ax.plot(s0 + xs, m[2] + xs * math.tan(math.radians(app)), ls="--", lw=1,
                        color="#8250df" if name == "NP_NE" else "#1a7f37", label=f"{name} {stk:.0f}/{dip:.0f}")
        ax.set_title(title, fontsize=9)
        ax.set_xlabel("Distance toward 040° (km)")
        ax.set_xlim(-3.5, 3.5); ax.set_aspect("equal")
    axes[0].set_ylabel("Depth (km)"); axes[0].invert_yaxis()
    axes[-1].legend(fontsize=7, frameon=False, loc="lower right")
    fig.suptitle("Aftershocks (blue), foreshocks (gold) and the mainshock (star); dashed: moment-tensor nodal planes through the mainshock",
                 fontsize=9)
    fig.savefig("fig_relocation.png", dpi=150)


if __name__ == "__main__":
    which = sys.argv[1:] or ["aftershocks", "relocation"]
    if "aftershocks" in which:
        fig_aftershocks()
    if "relocation" in which:
        fig_relocation()
    print("figures written")
