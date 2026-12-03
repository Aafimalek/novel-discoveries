"""Perform a calibrated-pixel search on a ranked, similar-lighting image pair."""
import argparse
from datetime import datetime
import json
from pathlib import Path

import cv2
import numpy as np
from scipy.ndimage import gaussian_filter, maximum_filter

from register_nac_local import match, remap
from search_registered_change import SCALES, contrast, core_mask, normalized

GRID_M = 1.5


def panel(before, after, choice, output, dates):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(len(choice), 2, figsize=(5.8, 2.2 * len(choice)), layout="constrained")
    for number, (fields, row) in enumerate(zip(choice, axes), 1):
        x, y = fields["x"], fields["y"]
        for axis, image, title in zip(row, (before, after), dates):
            cut = image[y-35:y+36, x-35:x+36]
            lo, hi = np.percentile(cut, [2, 98])
            axis.imshow(cut, cmap="gray", vmin=lo, vmax=hi, interpolation="nearest")
            axis.axvline(35, ymin=0, ymax=.09, color="#eab000", linewidth=.85)
            axis.axhline(35, xmin=0, xmax=.09, color="#eab000", linewidth=.85)
            axis.set_title(f"{number}. {title}", fontsize=10)
            axis.set_axis_off()
    fig.savefig(output, dpi=140)


def illumination_screen(first, second, valid, core):
    floors = [float(np.quantile(image[valid], .20)) for image in (first, second)]
    illuminated = valid & (first > floors[0]) & (second > floors[1])
    radius = cv2.distanceTransform(illuminated.astype("uint8"), cv2.DIST_L2, 5)
    return illuminated, core & (radius > 10), floors


def sunlit_contrast(first, second, illuminated, scale):
    weights = illuminated.astype("float32")
    log_ratio = np.zeros(first.shape, "float32")
    log_ratio[illuminated] = np.log(second[illuminated] / first[illuminated])
    smaller, wider = [gaussian_filter(log_ratio, s)
                      / np.maximum(gaussian_filter(weights, s), 1e-6) for s in (scale, 4*scale)]
    return smaller - wider


def ranks_on(scales, region, scores):
    ranks = []
    for scale in scales:
        score = normalized(scores(scale), region)
        score[~region] = -np.inf
        yy, xx = np.where((score == maximum_filter(score, size=2*scale+1)) & region & (score > 0))
        order = np.argsort(score[yy, xx], kind="stable")[-100:][::-1]
        ranks.extend({"x": int(col), "y": int(row), "sigma_pixels": scale, "score": float(score[row, col])}
                     for row, col in zip(yy[order], xx[order]))
    selected = []
    for row in sorted(ranks, key=lambda point: point["score"], reverse=True):
        if all((row["x"]-p["x"])**2+(row["y"]-p["y"])**2 >= 40**2 for p in selected):
            selected.append(row)
        if len(selected) == 10:
            break
    return selected


def run(a):
    footprints = json.loads(a.footprints.read_bytes())
    pairs = json.loads(a.ranking.read_bytes())["ranked_similar_pairs"]
    if not 1 <= a.pair_rank <= len(pairs):
        raise ValueError(f"Pair rank must be between 1 and {len(pairs)}")
    pair = pairs[a.pair_rank - 1]
    target = pair["centroid_lonlat"]
    items = {row["Product_name"]: row for group in ("before", "after") for row in footprints[group]["products"]}
    dated_products = [items[pair[role]] for role in ("before", "after")]
    dates = [datetime.fromisoformat(product["Observation_time"]).strftime("%B %Y") for product in dated_products]
    x, y = np.meshgrid(np.arange(-1800, 1800 + GRID_M, GRID_M, dtype="float32"),
                       np.arange(2800, -2800, -GRID_M, dtype="float32") + a.north_offset_m)
    try:
        first, second = [remap(a.root, product, x, y, target) for product in dated_products]
    except ValueError as error:
        if str(error) != "Empty approximate footprint":
            raise
        evidence = {"image_pair": pair, "pixel_spacing_m": GRID_M, "registration": None,
                    "north_offset_m": a.north_offset_m, "reason": str(error)}
        a.output.write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Comparable pair {a.pair_rank}: {error}", flush=True)
        return
    result = match(first, second)
    if result is None:
        evidence = {"image_pair": pair, "pixel_spacing_m": GRID_M, "registration": None}
        if a.north_offset_m:
            evidence["north_offset_m"] = a.north_offset_m
        a.output.write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Comparable pair {a.pair_rank} did not meet the registration criterion", flush=True)
        return
    matrix, diagnosis = result
    later = cv2.warpPerspective(second, matrix, first.shape[::-1], flags=cv2.INTER_LINEAR,
                                borderMode=cv2.BORDER_CONSTANT, borderValue=float("nan"))
    valid = np.isfinite(first) & np.isfinite(later) & (first > 0) & (later > 0)
    core = core_mask(valid)
    selected = ranks_on(SCALES, core, lambda size: contrast(first, later, valid, size))
    lit, sunlit_core, floors = illumination_screen(first, later, valid, core)
    checked = ranks_on(SCALES, sunlit_core, lambda size: sunlit_contrast(first, later, lit, size))
    data = {"image_pair": pair, "pixel_spacing_m": GRID_M, "registration": diagnosis,
            "common_px": int(valid.sum()), "screened_px": int(core.sum()), "candidates": selected,
            "sunlit_screened_px": int(sunlit_core.sum()), "brightness_floor": floors,
            "sunlit_candidates": checked,
            "original_candidates_remaining_after_shadow_mask": int(sum(sunlit_core[row["y"], row["x"]]
                                                                      for row in selected))}
    if a.north_offset_m:
        data["north_offset_m"] = a.north_offset_m
    a.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(diagnosis, f"common {valid.sum()*GRID_M**2/1e6:.3f} screened {core.sum()*GRID_M**2/1e6:.3f} km2", selected[:4])
    if a.figure is not None:
        panel(first, later, selected[:4], a.figure, dates)
    if a.screened_figure is not None:
        panel(first, later, checked[:4], a.screened_figure, dates)
    print("Sunlit screen", data["sunlit_screened_px"], data["original_candidates_remaining_after_shadow_mask"],
          checked[:4], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for field in ("root", "footprints", "ranking", "output"):
        p.add_argument(field, type=Path)
    p.add_argument("--figure", type=Path)
    p.add_argument("--screened-figure", type=Path)
    p.add_argument("--pair-rank", type=int, default=1)
    p.add_argument("--north-offset-m", type=int, default=0)
    run(p.parse_args())
