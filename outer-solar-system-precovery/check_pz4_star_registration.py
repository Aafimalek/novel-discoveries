"""Check the local DECam astrometry against stars in the Legacy Survey reference."""
import argparse
import json
from pathlib import Path
import warnings

from astropy.io import fits
from astropy.wcs import WCS
import numpy as np
from scipy.ndimage import gaussian_filter, maximum_filter


def read_image(path, band):
    with fits.open(path) as hdus, warnings.catch_warnings():
        warnings.simplefilter("ignore")
        hdu = next(h for h in hdus if h.data is not None and h.data.ndim in (2, 3))
        data = hdu.data
        if data.ndim == 3:
            data = data[hdu.header["BANDS"].index(band)]
        return np.asarray(data, dtype=float), WCS(hdu.header).celestial


def peaks(stamp, radius=3):
    smooth = gaussian_filter(stamp, 1.25)
    median = np.median(smooth)
    noise = 1.4826*np.median(np.abs(smooth-median))
    contrast = smooth-median
    candidates = (contrast == maximum_filter(contrast, size=2*radius+1)) & (contrast > 8*noise)
    result = []
    for y, x in zip(*np.nonzero(candidates)):
        if min(x, y, len(stamp)-1-y, stamp.shape[1]-1-x) < radius:
            continue
        box = slice(y-radius, y+radius+1), slice(x-radius, x+radius+1)
        crop = np.clip(contrast[box], 0, None)
        iy, ix = np.indices(crop.shape)-radius
        cy, cx = (iy*crop).sum()/crop.sum(), (ix*crop).sum()/crop.sum()
        result.append((float(x+cx), float(y+cy)))
    return np.array(result).reshape(-1, 2)


def check(root, row):
    source = root/row["source_file"]
    ref = root/f"pz4-dr10-coadd-{row['image_name'].removesuffix('.fits.fz')}.fits"
    ra, dec, band = row["nominal_ra"], row["nominal_dec"], row["archive_filter"]
    image, image_wcs = read_image(source, band)
    reference, reference_wcs = read_image(ref, band)
    center = np.array(image_wcs.world_to_pixel_values(ra, dec))
    x, y = map(int, np.round(center))
    start = np.array([x-65, y-65])
    crop = image[y-65:y+66, x-65:x+66]
    science_peaks = peaks(crop)+start
    reference_peaks = peaks(reference)
    science_peaks = science_peaks[np.linalg.norm(science_peaks-center, axis=1) >= 13.0]
    if not len(science_peaks) or not len(reference_peaks):
        return {"image": row["image_name"], "star_pairs": 0}
    sky_pos = reference_wcs.pixel_to_world_values(reference_peaks[:, 0], reference_peaks[:, 1])
    ref_in_science = np.column_stack(image_wcs.world_to_pixel_values(*sky_pos))
    distances = np.linalg.norm(science_peaks[:, None] - ref_in_science, axis=-1)
    pairs = [(i, j) for i, j in enumerate(distances.argmin(axis=1))
             if distances[i, j] < 2 and distances[:, j].argmin() == i]
    if not pairs:
        return {"image": row["image_name"], "star_pairs": 0}
    delta = np.array([science_peaks[i]-ref_in_science[j] for i, j in pairs])
    median_delta = np.median(delta, axis=0)
    residuals = np.linalg.norm(delta - median_delta, axis=1)
    scale = row["pixel_scale_arcsec"]
    return {"image": row["image_name"], "star_pairs": len(pairs),
            "median_decam_minus_dr10_pixels_xy": median_delta.tolist(),
            "median_shift_arcsec": float(np.linalg.norm(median_delta)*scale),
            "median_radial_residual_arcsec": float(np.median(residuals)*scale),
            "matched_stars_decam_xy": [science_peaks[i].tolist() for i, _ in pairs]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    raw = json.loads((args.root/"pz4-image-screen.json").read_bytes())
    rows = [check(args.root, row) for row in raw["pz4"]["screens"]
            if any(date in row["image_name"] for date in ("220915", "230520", "230615"))]
    for row in rows:
        print(row)
    (args.root/"pz4-local-astrometry.json").write_text(json.dumps(rows, indent=2)+"\n", encoding="utf-8")
