"""Draw science and static-reference stamps for two 2023 PZ4 candidates."""
import argparse
import json
from pathlib import Path

from astropy.time import Time
from matplotlib import pyplot as plt
from matplotlib.patches import Circle
import numpy as np
from scipy.ndimage import gaussian_filter

from measure_pz4_sources import load_stamp


def panel(ax, data, center, fitted):
    im = gaussian_filter(data, 1.25)
    yy, xx = np.indices(im.shape)
    floor = im[np.hypot(xx-center[0], yy-center[1]) > 13]
    median = np.median(floor)
    robust = 1.4826*np.median(np.abs(floor-median))
    ax.imshow((im-median)/robust, cmap="gray", origin="lower", vmin=-2, vmax=6)
    ax.add_patch(Circle(center, radius=3.5, color="#55d8ff", lw=1.2, fill=False))
    ax.scatter(*fitted, s=50, marker="+", color="#ffbe60", linewidths=1.05)
    ax.set(xlim=(11, 41), ylim=(11, 41), xticks=[], yticks=[])


def plot(root, output):
    screens = json.loads((root/"pz4-image-screen.json").read_bytes())["pz4"]["screens"]
    fits = json.loads((root/"pz4-source-fits.json").read_bytes())
    fig, axes = plt.subplots(2, 2, figsize=(7.25, 7.25))
    fig.subplots_adjust(top=.84, bottom=.12, left=.10, right=.96, wspace=.08, hspace=.17)
    for index, day in enumerate(("220915", "230615")):
        row = next(s for s in screens if day in s["image_name"])
        fitted = next(s for s in fits if day in s["image"])
        date = Time(row["archive_mjd"], format="mjd").iso[:10]
        band = row["archive_filter"]
        ra, dec = float(row["nominal_ra"]), float(row["nominal_dec"])
        paths = [root/row["source_file"],
                 root/f"pz4-dr10-coadd-{row['image_name'].removesuffix('.fits.fz')}.fits"]
        for col, path in enumerate(paths):
            data, wcs, x, y = load_stamp(path, ra, dec, band)
            fx, fy = wcs.world_to_pixel_values(fitted["ra"], fitted["dec"])
            ax = axes[index, col]
            panel(ax, data, (x, y), (float(fx), float(fy)))
            ax.set_title(f"{date}  ·  {band} band" if col == 0 else f"DR10  ·  {band} band", fontsize=11)
    fig.suptitle("Candidate precovery images of 2023 PZ4", y=.965, fontsize=17, weight="bold")
    fig.text(.28, .89, "DECam exposure", ha="center", fontsize=12, weight="bold")
    fig.text(.74, .89, "Static-sky reference", ha="center", fontsize=12, weight="bold")
    fig.text(.53, .067, "Blue circle  Horizons prediction     ·     Amber cross  fitted DECam centroid",
             ha="center", fontsize=9)
    fig.text(.53, .039, "Each panel spans approximately 8 arcseconds. Images have independent intensity scales.",
             ha="center", fontsize=8)
    fig.savefig(output, dpi=185, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    plot(args.root, args.output)
