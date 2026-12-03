"""Download Gaia DR4 epoch astrometry and extract the original along-scan inputs."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import urlopen

from astropy.io import fits
import numpy as np

SOURCES = {"hd111232": 5855730584310531200, "hd175167": 6421118739093252224}
DATA_LINK = "https://gea.esac.esa.int/data-server/data"
PER_CCD = ("obs_time_tcb", "scan_pos_angle", "colour_factor_al",
           "centroid_pos_al", "centroid_pos_error_al")
HEADER = ("transit_id", "ccd_index", "tcb_ns", "barycentric_correction_ns", "scan_angle_deg",
          "parallax_factor_al", "colour_factor_al", "position_mas", "error_mas")


def product_url(source_id, retrieval="EPOCH_ASTROMETRY"):
    return f"{DATA_LINK}?" + urlencode({
        "ID": source_id, "RELEASE": "Gaia DR4", "RETRIEVAL_TYPE": retrieval,
        "DATA_STRUCTURE": "DATAMODEL_GAIA", "FORMAT": "FITS", "VALID_DATA": "false",
    })


def extract(path, source_id, target):
    with fits.open(path, checksum=True) as hdul, target.open("w", newline="", encoding="ascii") as out:
        records = hdul[1].data
        if set(records["source_id"]) != {source_id} or len(set(records["transit_id"])) != len(records):
            raise ValueError(f"Wrong source or repeated transit in {path}")
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEADER)
        total_ccds = 0
        for record in sorted(records, key=lambda row: row["transit_id"]):
            used = record["used_by_agis_al"].astype(bool)
            total_ccds += len(used)
            for slot, time, angle, colour, value, sigma in zip(
                    np.flatnonzero(used), *(record[k][used] for k in PER_CCD), strict=True):
                fields = (record["obs_time_bary_corr"], angle, record["parallax_factor_al"], colour, value, sigma)
                if not np.isfinite(fields).all() or sigma <= 0:
                    raise ValueError(f"Invalid selected observation in {path}")
                writer.writerow((int(record["transit_id"]), int(slot), int(time), *(float(v) for v in fields)))
        return {
            "all_visit_count": len(records), "all_ccd_count": total_ccds,
            "ra_reference_deg": float(records["ra0"][0]), "dec_reference_deg": float(records["dec0"][0]),
            "transits_marked_blended": int(np.count_nonzero(records["blended"])),
            "transits_marked_multipeak": int(np.count_nonzero(records["multipeak"])),
        }


def read_nss_flags(path, source_id):
    with fits.open(path, checksum=True) as hdul:
        records = hdul[1].data
        if set(records["source_id"]) != {source_id}:
            raise ValueError(f"Unexpected source in {path}")
        indices = records["al_ccd_used"]
        solutions = {}
        for kind in np.unique(records["solution_type"]):
            choice = (records["solution_type"] == kind) & records["al_used"]
            solutions[str(kind)] = {str(records["transit_id"][i]): np.flatnonzero(indices[i]).tolist()
                                    for i in np.flatnonzero(choice)}
        primary = solutions["Orbital"]
        if any(value != primary for value in solutions.values()):
            raise ValueError(f"NSS solutions use different masks in {path}")
        return {"solution_types_with_same_mask": sorted(solutions), "accepted_visits": primary}


def fetch_fits(path, url):
    if path.exists():
        return
    with urlopen(url, timeout=120) as response:
        payload = response.read()
    if not payload.startswith(b"SIMPLE  ="):
        raise ValueError(f"Unexpected archive response for {path.name}")
    path.write_bytes(payload)


def acquire(inputs, output):
    output.mkdir(parents=True, exist_ok=True)
    inputs.mkdir(parents=True, exist_ok=True)
    metadata = {}
    masks = {}
    for target, source_id in SOURCES.items():
        path = inputs/f"{target}.fits"
        csv_path = output/f"{target}.csv"
        url = product_url(source_id)
        fetch_fits(path, url)
        counts = extract(path, source_id, csv_path)
        metadata[target] = {**counts, "source_id": str(source_id), "url": url,
                            "fits_sha256": sha256(path.read_bytes()).hexdigest(),
                            "fit_csv_sha256": sha256(csv_path.read_bytes()).hexdigest()}
        print(target, counts, metadata[target]["fit_csv_sha256"], flush=True)
        mask_path = inputs/f"{target}-nss-flags.fits"
        mask_url = product_url(source_id, "EPOCH_FLAGS_NSS")
        fetch_fits(mask_path, mask_url)
        masks[target] = {**read_nss_flags(mask_path, source_id),
                         "url": mask_url, "fits_sha256": sha256(mask_path.read_bytes()).hexdigest()}
    (output/"sources.json").write_text(json.dumps(metadata, indent=2, sort_keys=True)+"\n",
                                       encoding="ascii", newline="\n")
    (output/"nss-masks.json").write_text(json.dumps(masks, indent=2, sort_keys=True)+"\n",
                                         encoding="ascii", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fits_directory", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    acquire(args.fits_directory, args.output_directory)
