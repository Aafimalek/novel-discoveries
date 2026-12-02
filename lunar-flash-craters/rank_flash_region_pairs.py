"""Find coverage pairs across the published flash neighborhood and rank date brackets."""
import argparse
from datetime import datetime, timezone
from hashlib import file_digest
import json
from math import cos, pi
from pathlib import Path
import re

import cv2
import numpy as np
import spiceypy as spice

CENTER = (-9.7, -10.3)
RADIUS_M = 1737400.
SPACING_M = 50.
FLASH = datetime(2017, 3, 1, 17, 8, 46, tzinfo=timezone.utc)


def image_info(row):
    utc = datetime.fromisoformat(row["Observation_time"])
    lon, lat = np.radians(CENTER)
    zenith = np.array([cos(lat)*cos(lon), cos(lat)*np.sin(lon), np.sin(lat)])
    east = np.array([-np.sin(lon), cos(lon), 0.])
    north = np.cross(zenith, east)
    sun, _ = spice.spkpos("SUN", spice.str2et(row["Observation_time"].rstrip("Z")),
                         "IAU_MOON", "LT+S", "MOON")
    sun -= (RADIUS_M / 1000.) * zenith
    sun /= np.linalg.norm(sun)
    angle = float(np.degrees(np.arccos(np.clip(zenith @ sun, -1, 1))))
    azimuth = float(np.degrees(np.arctan2(east @ sun, north @ sun)) % 360)
    return {"id": row["Product_name"], "utc": row["Observation_time"],
            "relative_days": (utc-FLASH).total_seconds()/86400,
            "incidence": angle, "azimuth": azimuth, "emission": float(row["Emission_angle"]),
            "map_resolution": float(row["Map_resolution"]), "label_url": row["LabelURL"]}


def mask(row, x, y, factor):
    poly = np.asarray(re.findall(r"-?[\d.]+", row["Footprint_C0_geometry"]), dtype=float).reshape(-1, 2)
    poly = (poly-CENTER)*factor
    pixels = np.rint((poly-[x[0], y[0]])/SPACING_M).astype("int32")
    result = np.zeros((len(y), len(x)), dtype="uint8")
    cv2.fillPoly(result, [pixels], 1)
    return result.astype(bool)


def area(pixels):
    return int(pixels.sum()) * SPACING_M**2 / 1e6


def run(a):
    for kernel in a.kernels:
        spice.furnsh(str(kernel))
    sources = json.loads(a.footprints.read_bytes())
    values = {}
    shapes = {}
    factor = pi/180 * RADIUS_M * np.asarray([cos(np.radians(CENTER[1])), 1.])
    xs, ys = (np.arange(-f/2+SPACING_M/2, f/2, SPACING_M) for f in factor)
    for when in ("before", "after"):
        records = {}
        for row in sources[when]["products"]:
            if not all(row.get(name) for name in ("Map_resolution", "Emission_angle", "LabelURL", "Footprint_C0_geometry")):
                continue
            meta = image_info(row)
            if (meta["relative_days"] < 0) != (when == "before"):
                continue
            records[meta["id"]] = meta
            shapes[meta["id"]] = mask(row, xs, ys, factor)
        values[when] = records
    before = np.zeros((len(ys), len(xs)), dtype=bool)
    after = before.copy()
    for img in values["before"]:
        before |= shapes[img]
    for img in values["after"]:
        after |= shapes[img]
    near = np.zeros_like(before)
    comparable = np.zeros_like(before)
    pairs = []
    for first in values["before"].values():
        for second in values["after"].values():
            azimuth_delta = abs((first["azimuth"] - second["azimuth"] + 180) % 360 - 180)
            incidence_delta = abs(first["incidence"] - second["incidence"])
            selected = (abs(first["relative_days"])<=365.25 and second["relative_days"]<=365.25)
            qualifies = (azimuth_delta <= 20 and incidence_delta <= 6 and
                         all(8 <= v["incidence"] <= 75 and v["emission"] <= 25 and v["map_resolution"] <= 2
                             for v in (first, second)))
            if not selected and not qualifies:
                continue
            overlay = shapes[first["id"]] & shapes[second["id"]]
            if selected:
                near |= overlay
            if qualifies:
                comparable |= overlay
                intersection = area(overlay)
                if intersection >= .1:
                    x = float(xs[np.where(overlay)[1]].mean()/factor[0] + CENTER[0])
                    y = float(ys[np.where(overlay)[0]].mean()/factor[1] + CENTER[1])
                    pairs.append({"before": first["id"], "after": second["id"], "overlap_km2": intersection,
                                  "centroid_lonlat": [x, y], "azimuth_delta_deg": azimuth_delta,
                                  "incidence_delta_deg": incidence_delta, "within_one_year_each_side": bool(selected),
                                  "duration_days": second["relative_days"]-first["relative_days"]})
    pairs.sort(key=lambda row: (row["duration_days"], -row["overlap_km2"]))
    areas = {"box": before.size*SPACING_M**2/1e6, "any_before": area(before), "any_after": area(after),
             "any_before_and_after": area(before & after), "within_one_year_each_side": area(near),
             "similar_lighting_and_viewing": area(comparable)}
    with a.footprints.open("rb") as source:
        digest = file_digest(source, "sha256").hexdigest()
    output = {"source_sha256": digest, "grid_spacing_m": SPACING_M, "areas_km2": areas,
              "records": values, "ranked_similar_pairs": pairs}
    a.output.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("Archive results", {when: len(info) for when, info in values.items()}, areas, flush=True)
    print("Five shortest comparable pairs", pairs[:5], flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("footprints", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("kernels", type=Path, nargs=3)
    run(cli.parse_args())
