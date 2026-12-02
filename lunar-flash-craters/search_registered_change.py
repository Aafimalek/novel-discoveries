"""Screen the common registered footprint for compact, persistent brightening."""
import argparse
import json
from pathlib import Path

import cv2
import numpy as np
from PIL import Image, ImageSequence
from scipy.ndimage import gaussian_filter, maximum_filter

PRIMARY = ("M1402336478RC", "M1489079523RC")
SECONDARY = "M1300154425RC"
SCALES = (2, 4, 8)


def contrast(before, after, valid, scale):
    # Difference of Gaussians removes broad illumination offsets in log reflectance.
    floor = np.percentile(before[valid], 1) / 10
    ratio = np.zeros(before.shape, dtype=np.float32)
    ratio[valid] = np.log(np.maximum(after[valid], floor) / np.maximum(before[valid], floor))
    return gaussian_filter(ratio, scale) - gaussian_filter(ratio, 4 * scale)


def normalized(values, valid):
    center = np.median(values[valid])
    mad = np.median(np.abs(values[valid] - center))
    if not mad > 0:
        raise ValueError("Zero noise scale")
    return (values - center) / (1.4826 * mad)


def core_mask(valid):
    return cv2.distanceTransform(np.pad(valid, 1).astype("uint8"), cv2.DIST_L2, 5)[1:-1, 1:-1] >= 130


def positive_control(gif):
    with Image.open(gif) as image:
        frames = [np.float32(f.convert("L")) + 1 for f in ImageSequence.Iterator(image)]
    valid = np.ones(frames[0].shape, dtype=bool)
    interior = core_mask(valid)
    cy, cx = (n // 2 for n in valid.shape)
    details = {}
    for scale in SCALES:
        score = normalized(contrast(*frames, valid, scale), interior)
        core = score[cy - 15:cy + 16, cx - 15:cx + 16]
        controls = interior.copy()
        controls[cy - 100:cy + 101, cx - 100:cx + 101] = False
        details[str(scale)] = {"target_max": float(core.max()), "off_target_max": float(score[controls].max())}
    return details


def assess(root, control, output):
    with np.load(root) as images:
        before, after, repeat, secondary = (images[n] for n in ("before", *PRIMARY, SECONDARY))
    valid = np.isfinite(before) & np.isfinite(after) & np.isfinite(repeat)
    valid &= (before > 0) & (after > 0) & (repeat > 0)
    core = core_mask(valid)
    valid_secondary = np.isfinite(secondary) & (secondary > 0) & valid
    core_secondary = core_mask(valid_secondary)
    ranked = []
    for scale in SCALES:
        z22, z24 = (normalized(contrast(before, img, valid, scale), core) for img in (after, repeat))
        z18 = normalized(contrast(before, secondary, valid_secondary, scale), core_secondary)
        score = np.minimum(z22, z24)
        score[~core] = -np.inf
        peaks = (score == maximum_filter(score, size=2 * scale + 1)) & core & (score > 0)
        y, x = np.where(peaks)
        best = np.argsort(score[y, x], kind="stable")[-100:][::-1]
        for cy, cx in zip(y[best], x[best]):
            ranked.append({"x": int(cx), "y": int(cy), "sigma_pixels": scale, "score": float(score[cy, cx]),
                           "score_2022": float(z22[cy, cx]), "score_2024": float(z24[cy, cx]),
                           "score_2018": float(z18[cy, cx]) if core_secondary[cy, cx] else None})
    selected = []
    for row in sorted(ranked, key=lambda row: row["score"], reverse=True):
        if all((row["x"] - prev["x"])**2 + (row["y"] - prev["y"])**2 >= 40**2 for prev in selected):
            selected.append(row)
        if len(selected) == 25:
            break
    result = {"shape": before.shape, "pixel_m": 1, "common_valid_pixels": int(valid.sum()),
              "screened_pixels": int(core.sum()), "screened_2018_pixels": int(core_secondary.sum()),
              "primary_after": PRIMARY, "secondary_after": SECONDARY, "edge_buffer_pixels": 130,
              "control": positive_control(control), "ranked_locations": selected}
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Common {valid.sum() / 1e6:.3f} km², screened {core.sum() / 1e6:.3f} km²")
    print("Control:", result["control"])
    print("Top ranked:", selected[:4])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("registered", type=Path)
    cli.add_argument("control_gif", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    assess(args.registered, args.control_gif, args.output)
