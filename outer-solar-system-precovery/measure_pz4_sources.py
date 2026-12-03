"""Fit known-seeing point sources on DECam images and older static sky stacks."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import warnings

from astropy.io import fits
from astropy.wcs import WCS
import numpy as np
from scipy.ndimage import gaussian_filter
from scipy.optimize import least_squares

from screen_tno_cutouts import coord_distance


def load_stamp(path, ra, dec, band):
    with fits.open(path) as hdus, warnings.catch_warnings():
        warnings.simplefilter("ignore")
        hdu = next(h for h in hdus if h.data is not None and h.data.ndim in (2, 3))
        wcs = WCS(hdu.header).celestial
        data = hdu.data
        if data.ndim == 3:
            data = data[hdu.header["BANDS"].index(band)]
        x, y = map(float, wcs.world_to_pixel_values(ra, dec))
        x0, y0 = int(round(x))-26, int(round(y))-26
        stamp = np.asarray(data[y0:y0+53, x0:x0+53], dtype=float)
        field = wcs.slice((slice(y0, y0+53), slice(x0, x0+53)))
    if stamp.shape != (53, 53) or not np.isfinite(stamp).all() or np.count_nonzero(stamp) < 1000:
        raise ValueError("Insufficient valid pixel coverage")
    return stamp, field, x-x0, y-y0


def point_source(stamp, x, y, fwhm):
    yy, xx = np.indices(stamp.shape)
    sigma = fwhm / 2.35482
    smooth = gaussian_filter(stamp, sigma, truncate=3)
    sky_region = (np.hypot(xx-x, yy-y) >= 6) & (np.hypot(xx-x, yy-y) <= 19)
    nearby = smooth[sky_region]
    smooth_bg = np.median(nearby)
    noise = 1.4826 * np.median(np.abs(nearby-smooth_bg))
    if not np.isfinite(noise) or noise <= 0:
        raise ValueError("Invalid local background noise")
    raw_sky = stamp[sky_region]
    region = np.hypot(xx-x, yy-y) <= 8
    ix, iy, values = xx[region], yy[region], stamp[region]
    background = np.median(raw_sky)

    def kernel(dx, dy):
        return np.exp(-((ix-x-dx)**2+(iy-y-dy)**2)/(2*sigma**2))

    def fit(dx, dy):
        psf = kernel(dx, dy)
        amplitude, bg = np.linalg.lstsq(np.column_stack([psf, np.ones_like(psf)]), values, rcond=None)[0]
        return amplitude, bg

    def residual(params):
        dx, dy = params
        amplitude, bg = fit(dx, dy)
        return values - bg - amplitude*kernel(dx, dy)

    peak = least_squares(residual, (0, 0), bounds=(-4, 4))
    dx, dy = peak.x
    amplitude, bg = fit(dx, dy)
    fixed_amplitude, _ = fit(0, 0)
    raw_sigma = 1.4826*np.median(np.abs(raw_sky-background))
    dof = len(values)-4
    result = {
        "nominal_snr": float((fixed_amplitude/2 + bg-smooth_bg)/noise),
        "recentered_snr": float((amplitude/2 + bg-smooth_bg)/noise),
        "nominal_psf_amplitude_counts": float(fixed_amplitude),
        "fitted_psf_amplitude_counts": float(amplitude),
        "fitted_local_xy": [float(x+dx), float(y+dy)],
        "approximate_reduced_chi2": float(np.square(peak.fun/raw_sigma).sum()/dof),
        "fit_at_search_boundary": bool(np.any(np.abs(peak.x) > 3.95)),
        "fwhm_pixels": fwhm,
    }
    return result


def measure(root, row):
    science = root/row["source_file"]
    location = row["nominal_ra"], row["nominal_dec"]
    band = row["archive_filter"]
    stamp, wcs, x, y = load_stamp(science, *location, band)
    result = point_source(stamp, x, y, float(row["header"]["FWHM"]))
    ra, dec = map(float, wcs.pixel_to_world_values(*result["fitted_local_xy"]))
    result["ra"], result["dec"] = ra, dec
    result["residual_arcsec"] = coord_distance(*location, ra, dec)
    result["nominal_ra"], result["nominal_dec"] = location
    result["image"] = row["image_name"]
    result["archive_mjd"] = row["archive_mjd"]
    result["band"] = band
    result["science_sha256"] = row["sha256"]
    comparison = root/f"pz4-dr10-coadd-{row['image_name'].removesuffix('.fits.fz')}.fits"
    if comparison.is_file():
        try:
            clean, _, sx, sy = load_stamp(comparison, ra, dec, band)
            reference = point_source(clean, sx, sy, 4.0)
            result["dr10_at_fitted_position"] = {
                "nominal_snr": reference["nominal_snr"],
                "nominal_psf_amplitude_nanomaggy_per_pixel": reference["nominal_psf_amplitude_counts"],
                "sha256": sha256(comparison.read_bytes()).hexdigest(),
            }
        except (ValueError, KeyError) as err:
            result["dr10_error"] = str(err)
    print(row["image_name"], f"PSF S/N {result['nominal_snr']:.2f}, "
          f"fit offset {result['residual_arcsec']:.2f} arcsec, chi2 {result['approximate_reduced_chi2']:.2f}",
          "DR10", result.get("dr10_at_fitted_position", {}).get("nominal_snr"), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    raw = json.loads((args.root/"pz4-image-screen.json").read_text(encoding="utf-8"))
    rows = [measure(args.root, row) for row in raw["pz4"]["screens"]]
    (args.root/"pz4-source-fits.json").write_text(json.dumps(rows, indent=2)+"\n", encoding="utf-8")
