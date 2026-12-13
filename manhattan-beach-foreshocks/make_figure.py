"""Figure of the primary detections (forward templates, 9 x MAD) and the catalogue."""
import csv, json, math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from analyze import ts, dist_km, WIN, T_MS, T_M32
import config as C

DAY = 86400.0


def main():
    rows = [r for r in csv.DictReader(open("data/detections.csv"))
            if r["direction"] == "forward" and float(r["k"]) == 9.0 and r["subset"] == "all"]
    cat = [r for r in csv.DictReader(open("data/comcat.csv")) if r["net"] == "ci"
           and dist_km(float(r["latitude"]), float(r["longitude"])) <= C.TEMPLATE_RADIUS_KM
           and C.TEMPLATE_DEPTH_KM[0] <= float(r["depth"]) <= C.TEMPLATE_DEPTH_KM[1]]
    b0 = WIN["B"][0]
    c0 = WIN["C"][0]
    det_bf = [(ts(r["origin_time"]), float(r["magnitude"]) if r["magnitude"] else math.nan) for r in rows
              if WIN["B"][0] <= ts(r["origin_time"]) < WIN["F"][1]]
    det_c = [ts(r["origin_time"]) for r in rows if WIN["C"][0] <= ts(r["origin_time"]) < WIN["C"][1]]
    cat_bf = [(ts(r["time"]), float(r["mag"])) for r in cat if WIN["B"][0] <= ts(r["time"]) < WIN["F"][1]]
    rev = [r for r in csv.DictReader(open("data/detections.csv"))
           if r["direction"] == "reversed" and float(r["k"]) == 9.0]
    rev_bf = [ts(r["origin_time"]) for r in rev if WIN["B"][0] <= ts(r["origin_time"]) < WIN["F"][1]]
    rev_c = [ts(r["origin_time"]) for r in rev if WIN["C"][0] <= ts(r["origin_time"]) < WIN["C"][1]]

    fig, ax = plt.subplots(2, 1, figsize=(9, 6.5), sharex=True, constrained_layout=True)
    x = lambda t: (t - b0) / DAY
    a = ax[0]
    a.scatter([x(t) for t, m in det_bf], [m for t, m in det_bf], s=14, facecolor="none", edgecolor="#1f6feb",
              label=f"Template-matching detections ({len(det_bf)})")
    a.scatter([x(t) for t, m in cat_bf], [m for t, m in cat_bf], marker="x", s=30, color="#cf222e",
              label=f"ComCat events in the same volume ({len(cat_bf)})")
    for t, lab in ((T_M32, "M3.2"), (T_MS, "Mw 5.0")):
        a.axvline(x(t), color="0.4", lw=0.8, ls="--")
        a.text(x(t), a.get_ylim()[1] if False else 4.6, lab, ha="right", va="top", fontsize=8, rotation=90)
    a.set_ylabel("Magnitude")
    a.set_ylim(-0.5, 4.8)
    a.legend(loc="upper left", fontsize=8, frameon=False)
    a.set_title("Santa Monica Bay source volume (3 km radius, 8–20 km depth), 16–28 Nov 2026 UTC", fontsize=10)

    a = ax[1]
    tb = sorted(t for t, _ in det_bf)
    a.step([x(t) for t in [b0] + tb + [WIN["F"][1]]], list(range(len(tb) + 1)) + [len(tb)], where="post",
           color="#1f6feb", label="Detections, 16–28 Nov")
    tc = sorted(det_c)
    a.step([(t - c0) / DAY for t in [c0] + tc + [WIN["C"][1]]], list(range(len(tc) + 1)) + [len(tc)],
           where="post", color="0.5", label="Detections, control 5–17 Oct (shifted 42 days)")
    tr = sorted(rev_bf)
    a.step([x(t) for t in [b0] + tr + [WIN["F"][1]]], list(range(len(tr) + 1)) + [len(tr)], where="post",
           color="#bf8700", ls=":", label="Time-reversed templates, 16–28 Nov (false-alarm check)")
    for t in (T_M32, T_MS):
        a.axvline(x(t), color="0.4", lw=0.8, ls="--")
    a.set_ylabel("Cumulative count")
    a.set_xlabel("Days after 16 Nov 2026 00:00 UTC")
    a.legend(loc="upper left", fontsize=8, frameon=False)
    fig.savefig("figure.png", dpi=150)
    print("figure.png written")


if __name__ == "__main__":
    main()
