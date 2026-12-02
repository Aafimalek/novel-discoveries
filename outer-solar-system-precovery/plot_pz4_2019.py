"""Plot the candidate positions in calibrated and same-filter reference data."""
import argparse
import json
from pathlib import Path

from matplotlib import pyplot as plt
from matplotlib.lines import Line2D

from measure_pz4_sources import load_stamp
from plot_pz4_precovery import panel


def read(root, name):
    return json.loads((root / name).read_bytes())


def plot(root, output):
    measured = read(root, "decam-2019-candidate-astrometry.json")
    orbit = read(root, "decam-2019-orbit-crosscheck.json")
    probes = orbit["leave_each_2019_night_out"]
    manifest = {r["image"]: r for r in read(root, "decam-2019-manifest.json")}
    reference = {r["image"]: r for r in read(root, "decam-2019-validation-manifest.json")}
    fig, axes = plt.subplots(2, 3, figsize=(8.3, 6.35))
    fig.subplots_adjust(top=.86, bottom=.135, left=.10, right=.97, wspace=.12, hspace=.16)
    for j, row in enumerate(measured):
        name = row["image"]
        band = manifest[name]["filter"]
        forecast = probes[row["obstime"]]["withheld_2019"]["prediction_ra_dec_deg"]
        paths = [manifest[name]["file"], reference[name]["ps1"]["file"]]
        for i, path in enumerate(paths):
            ax = axes[i, j]
            data, wcs, x, y = load_stamp(root / path, *forecast, band)
            fx, fy = wcs.world_to_pixel_values(row["ra"], row["dec"])
            panel(ax, data, (x, y), (float(fx), float(fy)))
            ax.set(xlim=(x-14, x+14), ylim=(y-14, y+14))
        axes[0, j].set_title(f"{row['obstime'][:10]}  |  {band}  |  S/N {row['fitted_snr']:.2f}", fontsize=9)
    for i, name in enumerate(("DECam", "Pan-STARRS")):
        axes[i, 0].text(-.18, .5, name, transform=axes[i, 0].transAxes, rotation=90,
                        va="center", ha="center", fontsize=11)
    markers = [
        Line2D([0], [0], ls="", marker="o", mfc="none", mec="#1689b7",
               label="Orbit prediction with this night withheld"),
        Line2D([0], [0], ls="", marker="+", color="#a76210", label="Measured DECam position"),
    ]
    fig.suptitle("2019 DECam candidate detections of 2023 PZ4", fontsize=15, y=.97)
    fig.legend(handles=markers, loc="lower center", bbox_to_anchor=(.5, .047), ncol=2, frameon=False)
    fig.text(.5, .035, "Panels span about 7 arcseconds and use independent image stretches.",
             ha="center", fontsize=8)
    fig.savefig(output, dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    plot(args.root, args.output)
