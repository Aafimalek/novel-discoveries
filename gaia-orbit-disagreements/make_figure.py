"""Render the held-out Gaia predictions and the acceleration-vector comparison."""
import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

BLUE = "#006898"
ORANGE = "#a84c20"


def render(data, path):
    stars = data["stars"]
    primary = stars["hd111232"]
    holdout = primary["nss_mask_holdout"]["0.025"]
    fig, axes = plt.subplots(1, 2, figsize=(8.0, 3.1), layout="constrained",
                             gridspec_kw={"width_ratios": [1.45, 1.]})
    left, right = axes
    dates = 2000+(np.array(holdout["held_out_bjd"])-2451545)/365.25
    left.axhline(0, color="#888888", lw=.8)
    for name, color, marker, label in (
        ("orbit_only", ORANGE, "x", "Inner orbit only"),
        ("orbit_and_curvature", BLUE, "o", "Inner orbit + acceleration"),
    ):
        left.scatter(dates, holdout[name]["held_out_residual_mas"], color=color, marker=marker,
                     label=label, s=22, alpha=.82, linewidths=.8)
    left.set_title("Visits excluded from the Gaia catalog fits", fontsize=10)
    left.set_xlabel("Year")
    left.set_ylabel("Prediction residual (mas)")
    left.legend(loc="upper right", frameon=False, fontsize=8)
    right.axhline(0, color="#bbbbbb", lw=.8)
    right.axvline(0, color="#bbbbbb", lw=.8)
    central = primary["curvature"]["0.025"]
    found = central["models"]["orbit_and_curvature"]["coefficients"][6:8]
    nominal = primary["outer_forecast"]["nominal_acceleration_mas_yr2_east_north"]
    bounds = np.array(central["wild_sign_test"]["30"]["acceleration_marginal_95_percentile"])
    right.errorbar(*found, xerr=np.abs(np.array(found[0])-bounds[:, 0, None]),
                   yerr=np.abs(np.array(found[1])-bounds[:, 1, None]), color=BLUE, capsize=2, lw=1)
    for vector, color, label in ((found, BLUE, "Gaia epoch fit"), (nominal, ORANGE, "Published outer orbit")):
        right.annotate("", xy=vector, xytext=(0, 0),
                       arrowprops={"arrowstyle": "->", "color": color, "lw": 1.5})
        right.scatter(*vector, color=color, s=15, label=label)
    right.set_title("Sky-plane acceleration", fontsize=10)
    right.set(xlabel="East (mas yr⁻²)", ylabel="North (mas yr⁻²)", xlim=(-.16, .16), ylim=(-.20, .075))
    right.set_aspect("equal", adjustable="box")
    right.legend(loc="upper left", fontsize=8, frameon=False)
    fig.savefig(path, dpi=220)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    render(json.loads(args.results.read_bytes()), args.output)
