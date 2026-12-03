"""Locate the flash candidates in the two simultaneous April 2017 NAC detector strips."""
import argparse
import json
from pathlib import Path
import re
from xml.etree import ElementTree as ET

import cv2
import numpy as np

from register_nac_local import inspect_image, local_points, match

LEFT = "M1247257683LC.IMG"
RIGHT = "M1247257683RC.IMG"
SEPTEMBER = "M1323656557LC.IMG"
JULY = "M1412876929LC.IMG"
LEADING_ROWS = 6500
EDGE_SAMPLES = 384


def control_region(image, calibration, start):
    values = np.asarray(image[:LEADING_ROWS, start:start+EDGE_SAMPLES], dtype="float32")
    values = values * calibration[0] + calibration[1]
    return np.where(values > 0, values, np.nan)


def project_candidates_into_left(root, footprints, bridge, coordinates):
    rows = json.loads(footprints.read_bytes())["ODEResults"]["Products"]["Product"]
    archive = next(row for row in rows if row["Product_name"] == LEFT)
    corners = re.findall(r"-?[\d.]+", archive["Footprint_C0_geometry"])
    ground = local_points(np.asarray(corners, dtype=float).reshape(-1, 2)[:4]).astype("float32")
    left, _ = inspect_image(root, LEFT)
    height, width = left.shape
    image_edges = np.float32([[width-1, 0], [width-1, height-1], [0, height-1], [0, 0]])
    ground_to_left = cv2.getPerspectiveTransform(ground, image_edges)
    matrices = {(item["target"], item["source"]): np.array(item["matrix"])
                for item in bridge["pair_tests"] if item["status"] == "registered"}
    direct = matrices["february_2012", SEPTEMBER]
    relay = matrices["february_2012", JULY] @ matrices[JULY, SEPTEMBER]
    outputs = []
    for anchor in (direct, relay):
        common_to_april = np.linalg.inv(anchor @ matrices[SEPTEMBER, LEFT])
        projected = cv2.perspectiveTransform(coordinates, common_to_april)
        ground_xy = (projected - [1200, 1800]) * [1, -1]
        outputs.append(cv2.perspectiveTransform(ground_xy, ground_to_left))
    return outputs


def run(root, footprints, bridge_file, ranked, output):
    left, lc = inspect_image(root, LEFT)
    right, rc = inspect_image(root, RIGHT)
    starts = {}
    for product in (LEFT, RIGHT):
        label = root / (product[:-4].lower() + ".xml")
        starts[product] = next(node.text for node in ET.parse(label).iter()
                               if node.tag.endswith("}start_date_time"))
    if len(set(starts.values())) != 1:
        raise ValueError("The two detectors did not start together")
    locations = json.loads(ranked.read_bytes())["ranked_locations"][:2]
    coords = np.asarray([[[r["x"], r["y"]]] for r in locations], dtype=float)
    bridge = json.loads(bridge_file.read_bytes())
    left_projections = project_candidates_into_left(root, footprints, bridge, coords)
    tested = []
    for left_start, right_start in ((left.shape[1]-EDGE_SAMPLES, 0), (0, right.shape[1]-EDGE_SAMPLES)):
        fit = match(control_region(left, lc, left_start), control_region(right, rc, right_start))
        row = {"left_band_start": left_start, "right_band_start": right_start, "match": None}
        if fit is not None:
            right_to_left, diagnostics = fit
            right_projections = [cv2.perspectiveTransform(pts - [left_start, 0], np.linalg.inv(right_to_left))
                                 + [right_start, 0] for pts in left_projections]
            row["match"] = {"matrix": right_to_left.tolist(), **diagnostics,
                            "projected_right_samples_lines": [pts[:, 0, :].tolist() for pts in right_projections]}
        tested.append(row)
        print(row, flush=True)
    result = {"raw_left_shape": left.shape, "raw_right_shape": right.shape, "start_times": starts,
              "projected_left_samples_lines": [rows[:, 0, :].tolist() for rows in left_projections],
              "edge_matches": tested}
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "footprints", "bridge", "ranked", "output"):
        cli.add_argument(arg, type=Path)
    a = cli.parse_args()
    run(a.root, a.footprints, a.bridge, a.ranked, a.output)
