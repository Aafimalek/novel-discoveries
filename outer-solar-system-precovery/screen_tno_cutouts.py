"""Screen archived optical cutouts at nominal sky positions with a robust local noise check."""
import argparse
import csv
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import warnings

import numpy as np
from astropy.coordinates import SkyCoord
from astropy.io import fits
from astropy.time import Time
from astropy.wcs import WCS
from scipy.ndimage import convolve


def score(path, ra, dec, aperture_arcsec=0.83, search_arcsec=1.5):
    content = path.read_bytes()
    with fits.open(BytesIO(content)) as hdus:
        hdu = next((h for h in hdus if h.data is not None and h.data.ndim == 2 and h.data.size > 1), None)
        if hdu is None:
            raise ValueError(f"No image plane in {path.name}")
        im = np.asarray(hdu.data, dtype=float)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            wcs = WCS(hdu.header).celestial
        quality = {key: hdu.header.get(key) or hdus[0].header.get(key)
                   for key in ("MJD-OBS", "DATE-OBS", "EXPTIME", "FWHM", "SEEING", "FILTER", "CCDNUM", "EXTNAME", "MAGZERO")}
    x, y = wcs.world_to_pixel_values(ra, dec)
    scale = float(np.sqrt(np.abs(np.linalg.det(wcs.pixel_scale_matrix))) * 3600)
    if not np.isfinite((x,y,scale)).all() or scale <= 0:
        raise ValueError(f"Invalid WCS in {path.name}")
    radius = max(2, round(aperture_arcsec / scale))
    search = max(1, search_arcsec / scale)
    x0, y0 = int(round(float(x))), int(round(float(y)))
    if min(x0, y0, im.shape[1] - 1 - x0, im.shape[0] - 1 - y0) < radius + 2:
        raise ValueError(f"Nominal coordinate outside usable image in {path.name}: {(float(x), float(y))} / {im.shape}")
    if max(im.shape) > 400:
        ly, ry = max(0, y0-70), min(im.shape[0], y0+71)
        lx, rx = max(0, x0-70), min(im.shape[1], x0+71)
        im = im[ly:ry, lx:rx]
        wcs = wcs.slice((slice(ly, ry), slice(lx, rx)))
        x, y, x0, y0 = x-lx, y-ly, x0-lx, y0-ly
    iy, ix = np.ogrid[:im.shape[0], :im.shape[1]]
    distance = np.hypot(ix - x, iy - y)
    inner = np.median(im[np.isfinite(im) & (distance > 3*radius)])
    kx, ky = np.ogrid[-radius:radius+1, -radius:radius+1]
    disk = (kx**2 + ky**2) <= radius**2
    finite = np.isfinite(im)
    sums = convolve(np.where(finite, im - inner, 0), disk.astype(float), mode="constant", cval=0)
    valid = convolve(finite.astype(float), disk.astype(float), mode="constant", cval=0) == disk.sum()
    step = 2*radius + 1
    blanks = (ix % step == radius) & (iy % step == radius) & valid & (distance >= 3*radius)
    null = sums[blanks]
    if len(null) < 12:
        raise ValueError(f"Too few sky apertures in {path.name}: {len(null)}")
    background_aperture = np.median(null)
    mad = np.median(np.abs(null - background_aperture))
    noise = 1.4826 * mad
    if not np.isfinite(noise) or noise <= 0:
        raise ValueError(f"Zero or missing background noise in {path.name}")
    mask = valid & (distance <= search)
    if not mask.any():
        raise ValueError(f"No valid aperture at the nominal position in {path.name}")
    y_peak, x_peak = np.unravel_index(np.argmax(np.where(mask, sums, -np.inf)), im.shape)
    w = np.maximum(im - inner, 0) * (np.hypot(ix - x_peak, iy - y_peak) <= radius)
    w = np.nan_to_num(w, nan=0.0)
    if w.sum():
        cx, cy = float((w * ix).sum() / w.sum()), float((w * iy).sum() / w.sum())
    else:
        cx, cy = float(x_peak), float(y_peak)
    cra, cdec = wcs.pixel_to_world_values(cx, cy)
    shift = coord_distance(ra, dec, cra, cdec)
    return {"sha256": sha256(content).hexdigest(), "nominal_ra": ra, "nominal_dec": dec,
            "local_projected_xy": [float(x), float(y)],
            "cutout_shape_yx": list(im.shape), "pixel_scale_arcsec": scale,
            "aperture_radius_px": radius, "sky_apertures": len(null), "noise_aperture_counts": float(noise),
            "fixed_position_snr": float((sums[y0,x0] - background_aperture)/noise) if valid[y0,x0] else None,
            "max_local_snr": float((sums[y_peak,x_peak] - background_aperture)/noise),
            "centroid_ra": float(cra), "centroid_dec": float(cdec), "centroid_offset_arcsec": shift,
            "header": quality}


def coord_distance(ra, dec, ra2, dec2):
    return float(SkyCoord(ra, dec, unit="deg").separation(SkyCoord(ra2, dec2, unit="deg")).arcsec)


def horizons_positions(path):
    response = json.loads(path.read_text(encoding="utf-8"))["result"]
    table = response.split("$$SOE", 1)[1].split("$$EOE", 1)[0].strip()
    positions = []
    for line in table.splitlines():
        fields = [s.strip() for s in line.split(",")]
        time = Time.strptime(fields[0], "%Y-%b-%d %H:%M:%S.%f", scale="utc")
        ra, dec, mag, ra_sigma, dec_sigma = map(float, (fields[i] for i in (3, 4, 5, 7, 8)))
        positions.append((time.mjd, ra, dec, mag, ra_sigma, dec_sigma))
    return positions


def analyze(root, control):
    name = "2017-OF201" if control else "2023-PZ4"
    records = json.loads((root/f"mpc-{name}.json").read_text())[0]["ADES_DF"]
    rows = list(csv.DictReader((root/f"archive-{name}.tsv").open(encoding="utf-8-sig"), delimiter="\t"))
    times = Time([r["obstime"].removesuffix("Z") for r in records], format="isot", scale="utc").mjd
    hits = []
    errors = []
    positions = None if control else horizons_positions(root/"pz4-decam-horizons.json")
    for row in rows:
        image = row["Image"].split()[0]
        if control:
            if row["Telescope/Instrument"] != "CFHT/MegaCam":
                continue
            path = root/f"{image}-cutout.fits"
        else:
            if "_ooi_" not in image:
                continue
            stem = f'pz4-{image.removesuffix(".fits.fz")}'
            path = root/f"{stem}-neighbor.fits"
        candidates = [path] if path.exists() else []
        if not control:
            candidates += sorted(root.glob(f"{stem}-hdu*.fits"))
        if not candidates:
            errors.append({"image": image, "detail": f"No detector FITS for {image}"})
            continue
        obs_mjd = float(row["MJD"])
        j = int(np.argmin(np.abs(times-obs_mjd)))
        delta = float(abs(times[j]-obs_mjd)*86400)
        cadc_ra, cadc_dec = float(row["Object_RA"]), float(row["Object_Dec"])
        ra, dec, search = cadc_ra, cadc_dec, 1.5
        prediction = None
        if positions is not None:
            epoch, ra, dec, mag, ra_sigma, dec_sigma = min(positions, key=lambda v: abs(v[0]-obs_mjd))
            if abs(epoch-obs_mjd) * 86400 > 0.1:
                raise ValueError(f"Missing Horizons prediction for {image}")
            search = max(1.5, max(ra_sigma, dec_sigma) + 0.5)
            prediction = {"apparent_v": mag, "ra_3sigma_arcsec": ra_sigma, "dec_3sigma_arcsec": dec_sigma,
                          "cadc_separation_arcsec": coord_distance(ra, dec, cadc_ra, cadc_dec)}
        hit = None
        attempts = []
        for path in candidates:
            try:
                hit = score(path, ra, dec, search_arcsec=search)
                break
            except ValueError as exc:
                attempts.append(str(exc))
        if hit is None:
            errors.append({"image": image, "detector_errors": attempts})
            print(*attempts)
            continue
        hit["image_name"] = image
        hit["source_file"] = path.name
        hit["search_radius_arcsec"] = search
        if prediction is not None:
            hit["horizons"] = prediction
        hit["archive_mjd"] = obs_mjd
        hit["observatory"] = row["Telescope/Instrument"]
        hit["archive_filter"] = row["Filter"]
        hit["mpc_nearest_time_difference_s"] = delta
        hit["before_first_mpc_observation"] = bool(obs_mjd < min(times))
        if control and delta < 45:
            hit["mpc_obsid"] = records[j]["obsid"]
            hit["mpc_position_offset_arcsec"] = coord_distance(hit["centroid_ra"], hit["centroid_dec"],
                                                               float(records[j]["ra"]),float(records[j]["dec"]))
        print(image, f"fixed {hit['fixed_position_snr']} peak {hit['max_local_snr']:.2f}",
              f"offset {hit['centroid_offset_arcsec']:.2f}", hit.get("mpc_position_offset_arcsec"), flush=True)
        hits.append(hit)
    return {"target": name, "first_mpc_observation": min(r["obstime"] for r in records),
            "n_archive_rows": len(rows), "screens": hits, "unusable_cutouts": errors}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--control", action="store_true", help="Include optional 2017 OF201 test images")
    a=p.parse_args()
    result={"pz4":analyze(a.root, False)}
    if a.control:
        result["control"] = analyze(a.root, True)
    a.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n",encoding="utf-8")
