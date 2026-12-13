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
    ax[0].set_title("Aftershocks in the 3 km source volume, 1 h – 13.3 days after the Mw 5.0", fontsize=10)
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
    res = json.load(open("reloc_results.json"))
    rel = list(csv.DictReader(open("data/relocated.csv")))
    ref = res["reference_point"]
    kx = 111.195 * math.cos(math.radians(ref["lat"]))

    def xyz(r, cat=False):
        la, lo, z = (float(r["cat_lat"]), float(r["cat_lon"]), float(r["cat_depth_km"])) if cat else \
                    (float(r["lat"]), float(r["lon"]), float(r["depth_km"]))
        return np.array([(lo - ref["lon"]) * kx, (la - ref["lat"]) * 111.195, z])
    groups = {"foreshocks": [], "mainshock": [], "aftershocks": []}
    for r in rel:
        t = ts(r["origin_time"])
        g = "mainshock" if r["event_id"] == S.MAINSHOCK_ID else ("foreshocks" if t < T_MS else "aftershocks")
        groups[g].append(r)
    fit = res["main_fit"]
    strike = fit["strike"]
    dd = math.radians(strike + 90)                       # dip direction of the fitted plane
    u = np.array([math.sin(dd), math.cos(dd)])           # horizontal unit vector along dip direction
    fig, ax = plt.subplots(1, 3, figsize=(13, 4.6), constrained_layout=True)
    style = {"aftershocks": dict(s=10, color="#1f6feb", alpha=0.7), "foreshocks": dict(s=22, color="#bf8700", marker="s"),
             "mainshock": dict(s=180, color="#cf222e", marker="*")}
    for g, rows in groups.items():
        if not rows:
            continue
        C = np.array([xyz(r, True) for r in rows]); X = np.array([xyz(r) for r in rows])
        ax[0].scatter(C[:, 0], C[:, 1], s=6, color="0.7")
        ax[1].scatter(X[:, 0], X[:, 1], label=g, **style[g])
        ax[2].scatter(X[:, :2] @ u, X[:, 2], **style[g])
    for a, t in zip(ax[:2], ("Catalogue epicentres", "Relocated epicentres")):
        a.set_aspect("equal"); a.set_xlabel("East (km)"); a.set_ylabel("North (km)"); a.set_title(t, fontsize=10)
    ax[1].legend(fontsize=8, frameon=False)
    ms = [xyz(r) for r in groups["mainshock"]]
    if ms:
        m = ms[0]; s0 = m[:2] @ u
        xs = np.linspace(-4, 4, 2)
        for name, (stk, dip) in S.NODAL_PLANES.items():
            # apparent dip of each nodal plane in the section along u
            ddn = math.radians(stk + 90)
            app = math.degrees(math.atan(math.tan(math.radians(dip)) * math.cos(ddn - dd)))
            ax[2].plot(s0 + xs, m[2] + xs * math.tan(math.radians(app)), ls="--", lw=1,
                       label=f"{name} {stk:.0f}/{dip:.0f}")
        ax[2].plot(s0 + xs, m[2] + xs * math.tan(math.radians(fit["dip"])), color="k", lw=1.2,
                   label=f"fit {fit['strike']:.0f}/{fit['dip']:.0f}")
        ax[2].legend(fontsize=7, frameon=False)
    ax[2].invert_yaxis(); ax[2].set_aspect("equal")
    ax[2].set_xlabel(f"Distance toward {(strike + 90) % 360:.0f}° (km)"); ax[2].set_ylabel("Depth (km)")
    ax[2].set_title("Cross-section along the fitted dip direction", fontsize=10)
    fig.savefig("fig_relocation.png", dpi=150)


if __name__ == "__main__":
    which = sys.argv[1:] or ["aftershocks", "relocation"]
    if "aftershocks" in which:
        fig_aftershocks()
    if "relocation" in which:
        fig_relocation()
    print("figures written")
