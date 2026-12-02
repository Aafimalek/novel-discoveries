"""Check October 2019 and September 2022 pixels on the orbit fitted with June only."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from astropy.io import fits
import numpy as np
from scipy.ndimage import map_coordinates

from check_pz4_star_registration import read_image
from check_pz4_withheld_flux import measure
from remeasure_pz4_precovery import empirical_psf, fit_plate


OCTOBER = "2019-10-01T00:59:05.442Z"
GRID_STEP = 2
INNER = 6
OUTER = 34


def measure_epoch(files, forecast, offsets):
    science, reference, quality = files
    image, wcs = read_image(science, "i")
    static, swcs = read_image(reference, "i")
    ra, dec = forecast["prediction_ra_dec_deg"]
    nominal = np.asarray(wcs.world_to_pixel_values(ra, dec))
    correction, stars, _, _ = fit_plate(image, wcs, static, swcs, nominal)
    psf, num_psf = empirical_psf(image, stars)
    coords = np.asarray(wcs.world_to_pixel_values(
        ra + offsets[:, 0] / (3600 * np.cos(np.deg2rad(dec))),
        dec + offsets[:, 1] / 3600,
    )).T
    coords -= np.column_stack((np.ones(len(coords)), (coords - nominal) / 200)) @ correction
    yy, xx = np.indices((15, 15)) - 7
    keep = np.hypot(xx, yy) <= 7
    dx, dy = xx[keep], yy[keep]
    output = []
    with fits.open(quality) as masks:
        mask = masks[1].data
        if mask.shape != image.shape:
            raise ValueError("Quality mask and science detector shapes differ")
        for coord in coords:
            x, y = np.rint(coord).astype(int)
            if min(x, y, image.shape[1] - 1 - x, image.shape[0] - 1 - y) < 7:
                output.append(np.nan)
                continue
            if np.any(mask[y + dy, x + dx]) or not np.isfinite(image[y + dy, x + dx]).all():
                output.append(np.nan)
                continue
            sx, sy = coord - (x, y)
            mid = len(psf) // 2
            template = map_coordinates(psf, [dy + mid - sy, dx + mid - sx], order=3)
            output.append(measure(image, template, x, y, dx, dy))
    return np.asarray(output), {"time": forecast["obstime"],
                                "fixed_ra_dec_deg": forecast["prediction_ra_dec_deg"],
                                "plate_stars": len(stars), "psf_stars": num_psf,
                                "residual_arcsec": float(np.hypot(*forecast["observed_minus_predicted_arcsec_xy"])),
                                "sha256": {p.name: sha256(p.read_bytes()).hexdigest() for p in files}}


def main(a):
    orbit = json.loads(a.orbit.read_bytes())
    held = orbit["leave_each_2019_night_out"][OCTOBER]
    grid = range(-OUTER, OUTER + 1, GRID_STEP)
    offsets = np.asarray([(0, 0), *((x, y) for x in grid for y in grid
                                    if INNER <= np.hypot(x, y) <= OUTER)])
    rows = [measure_epoch(files, held[key], offsets)
            for files, key in ((a.october, "withheld_2019"), (a.september, "withheld_september"))]
    raw = np.vstack([row for row, _ in rows])
    usable = np.isfinite(raw).all(axis=0)
    if not usable[0] or usable.sum() < 500:
        raise ValueError("Too few common uncontaminated control positions")
    raw = raw[:, usable]
    med = np.median(raw[:, 1:], axis=1)
    mad = 1.4826 * np.median(abs(raw[:, 1:] - med[:, None]), axis=1)
    scores = (raw - med[:, None]) / mad[:, None]
    pair = scores.mean(axis=0)
    result = {"fit": "MPC catalog plus two June 2019 candidates",
              "orbit_sha256": sha256(a.orbit.read_bytes()).hexdigest(),
              "epochs": [dict(info, fluxes=flux.tolist(), scores=score.tolist())
                         for (_, info), flux, score in zip(rows, raw, scores)],
              "offset_arcsec": offsets[usable].tolist(), "grid_points_before_masks": len(offsets)-1,
              "controls_at_or_above_target": int((pair[1:] >= pair[0]).sum()),
              "controls_at_or_above_both_target_scores": int((scores[:, 1:] >= scores[:, [0]]).all(axis=0).sum()),
              "joint_target_score": float(pair[0]), "max_joint_control_score": float(pair[1:].max())}
    a.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Target {scores[:,0]}; mean {pair[0]:.3f}; {result['controls_at_or_above_target']}/{len(pair)-1}"
          f" control pairs this high, {result['controls_at_or_above_both_target_scores']} above both", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("orbit", type=Path)
    p.add_argument("output", type=Path)
    for name in ("october", "september"):
        p.add_argument(f"--{name}", type=Path, nargs=3, required=True, metavar=("SCIENCE", "REFERENCE", "QUALITY"))
    main(p.parse_args())
