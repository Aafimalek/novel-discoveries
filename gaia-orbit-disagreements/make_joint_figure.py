"""Plot the outer-period profile and held-out HARPS forecast residuals."""
import argparse
import json
from pathlib import Path

from astropy.time import Time
import matplotlib.pyplot as plt
from matplotlib.ticker import NullFormatter, ScalarFormatter
import numpy as np

from joint_orbit import ROOT, predictions, primary_rows, read_rv


def plot(output):
    results = json.loads((ROOT/"data/joint-orbit.json").read_text())
    velocity = read_rv(ROOT/"data/joint-rv/rv-eso.csv")
    keep = primary_rows(velocity) & (velocity.time >= Time("2019-01-01", scale="utc").tdb.jd)
    target = velocity.select(keep)
    profile = results["profile"]
    period = np.array([r["components"][1]["period_years"] for r in profile])
    delta = np.array([r["chi2"]-results["joint"]["chi2"] for r in profile])
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(8.2, 2.48), layout="constrained")
    ax.semilogx(period, delta, ".-", color="#156783", markersize=3, lw=1.15)
    ax.axhline(3.84, lw=.75, color="#696969", linestyle="--", label=r"$\Delta\chi^2=3.84$")
    published = [72.4776, 87.8850]
    ax.scatter(published, [delta[np.argmin(abs(period-p))] for p in published], s=19,
               color="#b75a35", zorder=4, label="Published periods")
    ax.set(xlim=(25, 430), ylim=(-.17, 6.4), xlabel="Outer period (years)", ylabel=r"Profile $\Delta\chi^2$")
    ax.set_xticks([30, 50, 100, 200, 400])
    ax.xaxis.set_major_formatter(ScalarFormatter())
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.legend(loc="upper right", frameon=False, fontsize=8)
    colors = ["#156783", "#b75a35", "#605493"]
    for (key, label), color in zip([("free", "Free period"), ("feng_period", "72.5 years"),
                                  ("xiao_period", "87.9 years")], colors, strict=True):
        row = results["training_through_2018"][key]["training"]
        offset = row["rv_offsets_m_s"]["HARPS-post"]
        residual = target.value-predictions(target, row)-offset
        bx.plot(Time(target.time, format="jd", scale="tdb").jyear, residual, ".",
                ms=3.5, color=color, alpha=.75, label=label)
    bx.axhline(0, lw=.75, color="#696969", linestyle="--")
    bx.set(xlabel="Held-out HARPS epoch (year)", ylabel=r"Velocity error (m s$^{-1}$)")
    bx.legend(loc="upper left", frameon=False, fontsize=8)
    for panel in (ax, bx):
        panel.spines[["top", "right"]].set_visible(False)
    fig.savefig(output, dpi=300)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    plot(parser.parse_args().output)
