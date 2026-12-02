"""Recalibrate the four candidate DECam detections using Gaia DR4 field stars."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path

from astropy.io import fits
from astropy.time import Time
import numpy as np
import pyarrow.parquet as parquet

from check_pz4_star_registration import peaks, read_image
from remeasure_pz4_precovery import empirical_psf, fit_candidate


STAR_COLUMNS = ("source_id", "ref_epoch", "ra", "dec", "pmra", "pmdec", "parallax", "phot_g_mean_mag", "ruwe")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def field(files, point, epoch):
    ra, dec = point
    conditions = [("ra", ">", ra - .045), ("ra", "<", ra + .045), ("dec", ">", dec - .045), ("dec", "<", dec + .045),
                  ("phot_g_mean_mag", ">", 14.5), ("phot_g_mean_mag", "<", 20), ("ruwe", "<", 1.4),
                  ("parallax", ">", -5), ("parallax", "<", 5)]
    stars = []
    for path in files:
        rows = parquet.read_table(path, columns=list(STAR_COLUMNS), filters=conditions).to_pylist()
        for row in rows:
            if row["pmra"] is None or row["pmdec"] is None:
                continue
            years = epoch - row["ref_epoch"]
            projected_ra = row["ra"] + row["pmra"] * years / (3_600_000 * np.cos(np.deg2rad(row["dec"])))
            projected_dec = row["dec"] + row["pmdec"] * years / 3_600_000
            stars.append((str(row["source_id"]), projected_ra, projected_dec))
    return sorted(stars)


def plate(data, wcs, center, stars):
    x, y = np.rint(center).astype(int)
    x0, y0 = max(0, x - 235), max(0, y - 235)
    crop = data[y0:y + 236, x0:x + 236]
    detections = peaks(np.where(np.isfinite(crop), crop, np.nanmedian(crop))) + [x0, y0]
    detections = detections[np.linalg.norm(detections - center, axis=1) > 18]
    positions = np.asarray([(ra, dec) for _, ra, dec in stars])
    gaia_pixels = np.column_stack(wcs.world_to_pixel_values(*positions.T))
    delta = np.linalg.norm(detections[:, None, :] - gaia_pixels, axis=2)
    nearest = np.argmin(delta, axis=1)
    forward = np.flatnonzero((delta.min(axis=1) < 3) & (np.argmin(delta, axis=0)[nearest] == np.arange(len(detections))))
    backward = nearest[forward]
    observed = detections[forward]
    correction = gaia_pixels[backward] - observed
    design = np.column_stack([np.ones(len(forward)), (observed - center) / 200])
    keep = np.ones(len(forward), dtype=bool)
    for _ in range(4):
        if keep.sum() < 8:
            raise ValueError(f"Only {keep.sum()} acceptable Gaia matches")
        beta = np.linalg.lstsq(design[keep], correction[keep], rcond=None)[0]
        residual = np.linalg.norm(correction - design @ beta, axis=1)
        spread = 1.4826 * np.median(abs(residual[keep] - np.median(residual[keep])))
        keep = residual <= max(.50, 4 * spread)
    d = design[keep]
    if len(d) < 8:
        raise ValueError("Insufficient Gaia matches after clipping")
    inverse = np.linalg.pinv(d)
    beta = inverse @ correction[keep]
    leverage = np.einsum("ij,ji->i", d, inverse)
    loo = (correction[keep] - d @ beta) / (1 - leverage[:, None])
    return beta, observed[keep], loo, [stars[j][0] for j in backward[keep]]


def measure(original, science_path, files, band):
    point = (original["ra"], original["dec"])
    epoch = Time(original["obstime"].removesuffix("Z"), scale="utc").tdb.jyear
    data, wcs = read_image(science_path, band)
    center = np.array(wcs.world_to_pixel_values(*point))
    stars = field(files, point, epoch)
    beta, matches, loo, ids = plate(data, wcs, center, stars)
    psf, used = empirical_psf(data, matches)
    xy, flux, _, spread, sky, cov, _ = fit_candidate(data, psf, center - beta[0])
    corrected = xy + np.r_[1, (xy - center) / 200] @ beta
    ra, dec = map(float, wcs.pixel_to_world_values(*corrected))
    separation = 3600 * np.hypot((ra - point[0]) * np.cos(np.deg2rad(point[1])), dec - point[1])
    scale = 3600 * np.sqrt(abs(np.linalg.det(wcs.pixel_scale_matrix)))
    return {"image": original["image"], "obstime": original["obstime"], "stn": "W84", "ra": ra, "dec": dec,
            "rmsra": original["rmsra"], "rmsdec": original["rmsdec"], "old_ra_dec_deg": list(point),
            "difference_arcsec": float(separation), "plate_loo_rms_arcsec_per_coordinate": float(np.mean(loo ** 2) ** .5 * scale),
            "gaia_match_source_ids": ids, "psf_templates": used, "candidate_snr": float((flux - sky) / spread),
            "detector_position_xy_zero_based": xy.tolist(), "centroid_sigma_arcsec": (np.sqrt(np.linalg.eigvalsh(cov)) * scale).tolist(),
            "science_sha256": digest(science_path)}


def quality(record, science, mask, expected_digest):
    mask_digest = digest(mask)
    if mask_digest != expected_digest:
        raise ValueError(f"Wrong data-quality input: {mask.name}")
    with fits.open(science) as image, fits.open(mask) as dq:
        if dq[1].header["CCDNUM"] != image[1].header["CCDNUM"] or dq[1].data.shape != image[1].data.shape:
            raise ValueError("Data-quality image does not match the science detector")
        x, y = np.rint(record["detector_position_xy_zero_based"]).astype(int)
        yy, xx = np.indices((11, 11)) - 5
        flags = dq[1].data[y-5:y+6, x-5:x+6][np.hypot(xx, yy) <= 5]
        count = int(np.count_nonzero(flags))
    return {"file": mask.name, "sha256": mask_digest, "pixels": int(flags.size), "nonzero_flags": count}


def run(args):
    entries = json.loads(args.gaia_manifest.read_bytes())
    groups = {"B323": [], "B332": []}
    for item in entries:
        path = args.gaia_directory / item["file"]
        if path.stat().st_size != item["bytes"] or digest(path) != item["sha256"]:
            raise ValueError(f"Wrong Gaia input: {path.name}")
        groups[item["region"]].append(path)
    originals = json.loads(args.astrometry_2019.read_bytes())
    records = json.loads(args.science_2019_manifest.read_bytes())
    image_records = {record["image"]: record for record in records if "file" in record}
    mask_records = {row["image"]: row["mask"] for row in json.loads(args.validation_2019.read_bytes())}
    checked = []
    masks = {}
    for original in originals:
        row = image_records[original["image"]]
        science = args.science_2019_directory / row["file"]
        report = measure(original, science, groups["B323"], row["filter"])
        assert report["science_sha256"] == row["sha256"]
        entry = mask_records[original["image"]]
        masks[original["image"]] = quality(report, science, args.science_2019_directory / entry["file"], entry["sha256"])
        checked.append(report)
    september = json.loads(args.astrometry_september.read_bytes())
    latest = measure(september, args.september_science, groups["B332"], "i")
    assert latest["science_sha256"] == september["input_sha256"]["science"]
    masks[september["image"]] = quality(latest, args.september_science, args.september_quality_mask,
                                       september["input_sha256"]["quality_mask"])
    for row in (*checked, latest):
        print(row["obstime"], len(row["gaia_match_source_ids"]), row["difference_arcsec"], row["candidate_snr"], flush=True)
    bundle = {"gaia_manifest_sha256": digest(args.gaia_manifest), "earlier": checked, "september": latest, "quality": masks}
    args.output.write_text(json.dumps(bundle, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("gaia_manifest", "gaia_directory", "astrometry_2019", "science_2019_manifest", "validation_2019",
                 "science_2019_directory", "astrometry_september", "september_science", "september_quality_mask", "output"):
        parser.add_argument(name, type=Path)
    run(parser.parse_args())
