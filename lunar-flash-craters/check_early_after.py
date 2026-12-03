"""Test whether the April 2017 near-terminator frame can support an earlier bracket."""
import argparse
import json
from pathlib import Path

import cv2
import numpy as np

from check_top_locations import local_check
from register_nac_local import match, remap

PRODUCT = "M1247257683LC.IMG"


def run(root, footprints, registered, ranked, output):
    products = json.loads(footprints.read_bytes())["ODEResults"]["Products"]["Product"]
    product = next(row for row in products if row["Product_name"] == PRODUCT)
    with np.load(registered) as data:
        before = data["before"]
    x, y = np.meshgrid(np.arange(-1200, 1201, dtype="float32"), np.arange(1800, -1801, -1, dtype="float32"))
    after = remap(root, product, x, y)
    positive = np.isfinite(after) & (after > 0)
    alignment = match(before, after)
    result = {"product": PRODUCT, "date": product["Observation_time"],
              "archive_incidence_deg": float(product["Incidence_angle"]),
              "approximate_box_finite_pixels": int(np.isfinite(after).sum()),
              "approximate_box_positive_pixels": int(positive.sum()), "alignment": None}
    if alignment is not None:
        transform, measure = alignment
        result["alignment"] = measure
        aligned = cv2.warpPerspective(after, transform, before.shape[::-1], borderMode=cv2.BORDER_CONSTANT,
                                      borderValue=float("nan"))
        rows = json.loads(ranked.read_bytes())["ranked_locations"][:2]
        result["locations"] = [local_check({"before": before, PRODUCT[:-4]: aligned}, row, i)
                               for i, row in enumerate(rows, start=1)]
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "footprints", "registered", "ranked", "output"):
        cli.add_argument(name, type=Path)
    a = cli.parse_args()
    run(a.root, a.footprints, a.registered, a.ranked, a.output)
