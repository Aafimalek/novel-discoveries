"""Compare September fluxes at two fixed positions using the same sky and PSF."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from scipy.ndimage import map_coordinates

from check_pz4_star_registration import read_image
from remeasure_pz4_precovery import empirical_psf, fit_plate


def measure(data, template, x, y, dx, dy):
    values = data[y + dy, x + dx]
    design = np.column_stack((template, np.ones(len(values))))
    amplitude, _ = np.linalg.lstsq(design, values, rcond=None)[0]
    return float(amplitude)


def main(args):
    orbit = json.loads(args.orbit.read_bytes())
    data, wcs = read_image(args.science, "i")
    ref, ref_wcs = read_image(args.reference, "i")
    keys = ["catalog_only_predictions", "with_2019_predictions"]
    positions = np.asarray([orbit[key][-1]["prediction_ra_dec_deg"] for key in keys])
    detectors = np.asarray(wcs.world_to_pixel_values(*positions.T)).T
    nominal = detectors.mean(axis=0)
    correction, stars, _, _ = fit_plate(data, wcs, ref, ref_wcs, nominal)
    psf, n_psf = empirical_psf(data, stars)
    detector_xy = detectors - np.column_stack([np.ones(len(detectors)),
                                                (detectors - nominal) / 200]) @ correction
    midpoint = detector_xy.mean(axis=0)
    stamp_x, stamp_y = np.round(midpoint).astype(int)
    center = np.array([stamp_x, stamp_y])
    yy, xx = np.indices((15, 15)) - 7
    keep = np.hypot(xx, yy) <= 7
    dx, dy = xx[keep], yy[keep]
    psf_center = len(psf) // 2

    def template(offset):
        east, north = offset
        return map_coordinates(psf, [dy + psf_center - north, dx + psf_center - east], order=3)

    blank_psf = template(midpoint - center)
    fluxes = np.array([measure(data, blank_psf, stamp_x + ox, stamp_y + oy, dx, dy)
                       for oy in range(-65, 66, 13) for ox in range(-65, 66, 13)
                       if np.hypot(ox, oy) >= 16])
    background = float(np.median(fluxes))
    scatter = float(1.4826 * np.median(abs(fluxes - background)))
    if not scatter > 0:
        raise ValueError("Could not estimate the local matched-filter scatter")
    solutions = {}
    for key, coords, centroid in zip(keys, positions, detector_xy):
        flux = measure(data, template(centroid - center), stamp_x, stamp_y, dx, dy)
        solutions[key] = {"obstime": orbit[key][-1]["obstime"], "fixed_ra_dec_deg": coords.tolist(),
                          "fixed_amplitude": flux, "fixed_snr": (flux - background) / scatter}
        print(key, solutions[key], flush=True)
    digests = {key: sha256(getattr(args, key).read_bytes()).hexdigest()
               for key in ("orbit", "science", "reference")}
    out = {"solutions": solutions, "input_sha256": digests, "matched_stars": len(stars),
           "psf_stars": n_psf, "local_noise_stamps": len(fluxes), "sky_median": background,
           "sky_mad_scale": scatter}
    args.output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("orbit", "science", "reference", "output"):
        parser.add_argument(name, type=Path)
    main(parser.parse_args())
