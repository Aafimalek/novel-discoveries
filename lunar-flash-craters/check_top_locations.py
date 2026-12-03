"""Refine registration on surrounding terrain and measure each candidate's core."""
import argparse
import json
from pathlib import Path

import cv2
import numpy as np
from scipy.ndimage import gaussian_filter

from register_nac_local import OTHER_BEFORE


def intensities(window):
    # Work in log reflectance so multiplicative illumination shifts are additive.
    return np.log(np.maximum(window, np.percentile(window, 1) / 10)).astype("float32")


def align(reference, alternative, outside):
    dx = np.eye(2, 3, dtype="float32")
    high = lambda img: img - gaussian_filter(img, 5)
    score, warp = cv2.findTransformECC(high(reference), high(alternative), dx, cv2.MOTION_TRANSLATION,
                                       (cv2.TERM_CRITERIA_COUNT | cv2.TERM_CRITERIA_EPS, 100, 1e-7),
                                       outside.astype("uint8"), 3)
    if np.linalg.norm(warp[:, 2]) > 6:
        raise ValueError("Local registration moved more than six analysis pixels")
    aligned = cv2.warpAffine(alternative, warp, reference.shape[::-1], borderMode=cv2.BORDER_REPLICATE,
                             flags=cv2.INTER_LINEAR | cv2.WARP_INVERSE_MAP)
    return aligned, float(score), warp[:, 2].tolist()


def local_check(images, row, rank):
    x, y = row["x"], row["y"]
    extent = 50
    ys, xs = np.ogrid[-extent:extent+1, -extent:extent+1]
    distances = np.hypot(ys, xs)
    registration = (distances >= 15) & (distances < 46)
    surroundings = (distances >= 18) & (distances <= 45)
    crop = (slice(y-extent, y+extent+1), slice(x-extent, x+extent+1))
    base = intensities(images["before"][crop])
    result = {}
    for name, array in images.items():
        cut = array[crop]
        if not np.isfinite(cut).all() or not (cut > 0).all():
            result[name] = {"status": "no fully usable local tile"}
            continue
        try:
            if name == "before":
                aligned, correlation, shift = base, 1., [0., 0.]
            else:
                aligned, correlation, shift = align(base, intensities(cut), registration)
        except (cv2.error, ValueError) as error:
            result[name] = {"status": str(error)}
            continue
        delta = aligned - base
        corrected = delta - np.median(delta[surroundings])
        result[name] = {
            "core_delta_percent": [float(100 * np.expm1(corrected[distances <= radius].mean()))
                                   for radius in (2, 4, 8)],
            "registration_shift_xy": shift, "registration_ecc": correlation,
        }
    return {"rank": rank, "x": x, "y": y, "registered_crops": result,
            "other_before": OTHER_BEFORE[:-4]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("ranked", type=Path)
    cli.add_argument("output", type=Path)
    a = cli.parse_args()
    with np.load(a.data) as file:
        images = {key: file[key] for key in file.files}
    selected = json.loads(a.ranked.read_bytes())["ranked_locations"][:10]
    result = [local_check(images, row, rank) for rank, row in enumerate(selected, start=1)]
    a.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for row in result:
        print(row["rank"], {name: product.get("core_delta_percent", product.get("status"))
                            for name, product in row["registered_crops"].items()})
