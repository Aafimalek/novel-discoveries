"""Test the highest sunlit peak of the north tile in sharper pre-flash images."""
import argparse
from datetime import datetime
from hashlib import file_digest
import json
from pathlib import Path

import cv2
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from register_nac_local import MOON_RADIUS_M, match, remap


BASE = "M193017601RC.IMG"
POST = "M1394109545RC.IMG"
BEFORE = ("M104577112LC.IMG", "M183589114RC.IMG")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def show(images, records, output):
    fig, panels = plt.subplots(1, len(images), figsize=(3.1 * len(images), 3.2), layout="constrained")
    for axis, (product, image) in zip(panels, images.items()):
        center = image.shape[0] // 2
        core = image[center-40:center+41, center-40:center+41]
        finite = core[np.isfinite(core)]
        lo, hi = np.quantile(finite, [.02, .98])
        axis.imshow(core, cmap="gray", vmin=lo, vmax=hi, interpolation="nearest")
        axis.axvline(40, ymin=0, ymax=.13, color="#eab000", linewidth=.85)
        axis.axhline(40, xmin=0, xmax=.13, color="#eab000", linewidth=.85)
        day = datetime.fromisoformat(records[product]["Observation_time"]).strftime("%Y-%m-%d")
        axis.set_title(f"{day}\n{product.removesuffix('.IMG')}", fontsize=10)
        axis.set_axis_off()
    fig.suptitle("81 m crops at the leading northern candidate")
    fig.savefig(output, dpi=160)
    plt.close(fig)


def run(args):
    site = json.loads(args.tile.read_bytes())
    if site["north_offset_m"] != 5600:
        raise ValueError("Expected the 5.6 km north tile")
    peak = site["sunlit_candidates"][0]
    longitude, latitude = site["image_pair"]["centroid_lonlat"]
    m_per_degree = np.pi / 180 * MOON_RADIUS_M
    target = [longitude + (-1800 + 1.5 * peak["x"]) / (m_per_degree * np.cos(np.radians(latitude))),
              latitude + (2800 + site["north_offset_m"] - 1.5 * peak["y"]) / m_per_degree]
    footprints = json.loads(args.footprints.read_bytes())
    products = {entry["Product_name"]: entry for epoch in ("before", "after") for entry in footprints[epoch]["products"]}
    axis = np.arange(-args.half_width_m, args.half_width_m + 1, dtype=np.float32)
    x, y = np.meshgrid(axis, axis[::-1])
    first = remap(args.inputs, products[BASE], x, y, target)
    after = remap(args.inputs, products[POST], x, y, target)
    post_match = match(first, after)
    diagnostics = {}
    aligned = {}
    for image in (*BEFORE, BASE, POST):
        product = products[image]
        labels = args.inputs / image.replace(".IMG", ".xml").lower()
        diagnostics[image] = {"date": product["Observation_time"], "scale_m_px": float(product["Map_resolution"]),
                              "incidence_deg": float(product["Incidence_angle"]),
                              "image_sha256": digest(args.inputs / image), "label_sha256": digest(labels)}
        if image == BASE:
            aligned[image] = first
            diagnostics[image]["registration"] = {"reference": True}
            continue
        source = after if image == POST else remap(args.inputs, product, x, y, target)
        result = post_match if image == POST else match(first, source)
        if result is None and image in BEFORE and post_match is not None:
            branch = match(after, source)
            if branch is not None:
                result = post_match[0] @ branch[0], branch[1]
                diagnostics[image]["registration_via"] = POST
        diagnostics[image]["registration"] = result[1] if result is not None else None
        if result is not None:
            aligned[image] = cv2.warpPerspective(source, result[0], first.shape[::-1], flags=cv2.INTER_LINEAR,
                                                  borderMode=cv2.BORDER_CONSTANT, borderValue=float("nan"))
    report = {"location_lon_lat_deg": target, "broad_tile_sha256": digest(args.tile), "images": diagnostics,
              "half_width_m": args.half_width_m}
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(diagnostics, indent=2), flush=True)
    if args.figure is not None:
        show(aligned, products, args.figure)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("inputs", "footprints", "tile", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--figure", type=Path)
    parser.add_argument("--half-width-m", type=int, default=1000)
    run(parser.parse_args())
