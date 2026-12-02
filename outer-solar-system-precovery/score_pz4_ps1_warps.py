"""Check both frozen 2023 PZ4 trajectories on independent Pan-STARRS exposures."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import warnings

from astropy.io import fits
from astropy.time import Time, TimeDelta
from astropy.utils import iers
from astropy.wcs.utils import proj_plane_pixel_scales
import numpy as np

from check_pz4_star_registration import read_image
from fit_pz4_orbit import Dynamics, SCALES
from score_pz4_fixed_track import forced_amplitudes


WIDTHS_ARCSEC = (1.0, 1.3, 1.6)
COORDINATES = np.arange(-18, 18.1, 3)
OFFSETS = np.array([(0., 0.), *((x, y) for x in COORDINATES for y in COORDINATES
                               if 5 <= np.hypot(x, y) <= 18)])


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def measure(warps, image_root, predictions, width):
    exposures = {}
    for row, (ra, dec) in zip(warps, predictions):
        path = image_root / row["file"]
        if digest(path) != row["sha256"]:
            raise ValueError(f"Image provenance mismatch: {path.name}")
        _, wcs = read_image(path, row["filter"])
        scale = 3600 * np.prod(proj_plane_pixel_scales(wcs)) ** 0.5
        center_x, center_y = wcs.world_to_pixel_values(ra, dec)
        if not np.isfinite(center_x + center_y):
            continue
        coords = np.column_stack((ra + OFFSETS[:, 0] / (3600 * np.cos(np.deg2rad(dec))),
                                 dec + OFFSETS[:, 1] / 3600))
        raw = np.array(forced_amplitudes(path, coords, row["filter"], width / scale), dtype=float)
        usable = np.isfinite(raw)
        if not usable[0] or usable[1:].sum() < 50:
            continue
        controls = raw[1:][usable[1:]]
        median = np.median(controls)
        spread = 1.4826 * np.median(abs(controls - median))
        if not spread > 0:
            continue
        values = (raw - median) / spread
        current = exposures.get(row["exposure"])
        if current is None or int(usable.sum()) > current[0]:
            exposures[row["exposure"]] = (int(usable.sum()), row, values)
    return exposures


def summarize(exposures, filters):
    nights = defaultdict(list)
    for _, row, scores in exposures.values():
        if row["filter"] in filters:
            nights[row["utc_midpoint"][:10]].append(scores)
    if not nights:
        return None
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        vectors = np.array([np.nanmean(nights[date], axis=0) for date in sorted(nights)])
    shared = np.isfinite(vectors).all(axis=0)
    combined = np.mean(vectors[:, shared], axis=0)
    median = np.median(vectors[:, shared], axis=0)
    return {"exposures": sum(len(rows) for rows in nights.values()), "nights": len(nights),
            "controls": len(combined) - 1, "target": float(combined[0]),
            "at_or_above_target": int(np.sum(combined[1:] >= combined[0])),
            "median_night_target": float(median[0]),
            "median_controls_at_or_above_target": int(np.sum(median[1:] >= median[0])),
            "median_night_controls": median[1:].tolist(),
            "night_target_scores": dict(zip(sorted(nights), vectors[:, 0].tolist())),
            "control_scores": combined[1:].tolist()}


def run(args):
    iers.conf.auto_download = False
    catalog = json.loads(args.catalog.read_bytes())[0]["ADES_DF"]
    fits_record = json.loads(args.orbit_fit.read_bytes())
    if len(catalog) != 21 or digest(args.catalog) != fits_record["input_sha256"]["catalog"]:
        raise ValueError("Wrong input observation set for the frozen orbit")
    rows = [row for row in json.loads(args.manifest.read_bytes()) if "sha256" in row]
    for row in rows:
        head = fits.getheader(args.images / row["file"])
        if head["TIMESYS"] != "TAI" or head["FPA.TELESCOPE"] != "PS1":
            raise ValueError(f"Unexpected exposure provenance: {row['file']}")
        tai = Time(head["MJD-OBS"], format="mjd", scale="tai") + TimeDelta(head["EXPTIME"] / 2, format="sec")
        if abs(tai.mjd - row["cadc_mid_mjd"]) * 86400 > 2:
            raise ValueError(f"Catalog and FITS midpoint disagree: {row['file']}")
        row["utc_midpoint"] = tai.utc.isot + "Z"

    probes = [{"stn": "F51", "obstime": row["utc_midpoint"]} for row in rows]
    model = Dynamics(args.orbit_inputs, catalog, probes, False)
    times, observers = model.inputs(probes)
    report = {}
    for name in ("catalog_only", "catalog_plus_three_2019"):
        state = np.asarray(fits_record[name]["state"]) / SCALES
        predictions = np.rad2deg(model.predict(state, times, observers))
        widths = {}
        for width in WIDTHS_ARCSEC:
            measurements = measure(rows, args.images, predictions, width)
            widths[str(width)] = {
                "all_filters": summarize(measurements, "grizy"),
                "gri": summarize(measurements, "gri"),
                "used_cutouts": [row["file"] for _, row, _ in measurements.values()],
            }
        report[name] = widths
    payload = {"inputs": {name: digest(getattr(args, name)) for name in ("catalog", "orbit_fit", "manifest")},
               "station_sha256": digest(args.orbit_inputs / "station-F51.json"),
               "matched_cutouts": len(rows), "analyses": report}
    args.output.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("Scored", len(rows), "warp cutouts at both frozen tracks", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("catalog", "orbit_fit", "manifest", "orbit_inputs", "images", "output"):
        parser.add_argument(name, type=Path)
    run(parser.parse_args())
