"""Extract the WASP-4 summary, data flags and non-single-star records from Gaia DR4."""
import argparse
import json
from math import cos, hypot, radians
from pathlib import Path

import pyarrow.parquet as parquet

from fetch_inputs import digest


SOURCE_ID = 6535499658122055552
REFERENCE_POSITION = (353.5628575, -42.0614025)  # SIMBAD, ICRS
REFERENCE_EPOCH = 2000.0
SUMMARY_FIELDS = (
    "source_id", "designation", "ref_epoch", "ra", "ra_error", "dec",
    "dec_error", "parallax", "parallax_error", "pmra", "pmra_error", "pmdec",
    "pmdec_error", "ruwe", "astrometry_origin", "astrometric_n_obs_al",
    "astrometric_n_good_obs_al", "astrometric_matched_transits", "astrometric_excess_noise",
)


def extract(manifest, directory):
    result = {
        "reference_source_id": str(SOURCE_ID), "reference_position_deg": REFERENCE_POSITION,
        "reference_epoch": REFERENCE_EPOCH, "catalogs": {},
    }
    for entry in manifest:
        catalog = entry["catalog"]
        path = directory / entry["file"]
        if path.stat().st_size != entry["bytes"] or digest(path) != entry["sha256"]:
            raise ValueError(f"Released data file does not match the pinned bytes: {path}")
        dataset = parquet.ParquetFile(path)
        columns = {
            "GaiaSource": SUMMARY_FIELDS,
            "AllSourceFlags": ("source_id", "has_epoch_astrometry", "has_epoch_image",
                               "has_epoch_photometry", "has_epoch_rv", "non_single_star"),
        }.get(catalog, ("source_id", "solution_type"))
        metadata = dataset.metadata
        source_col = next(i for i in range(metadata.num_columns) if dataset.schema.column(i).path == "source_id")
        limits = [metadata.row_group(i).column(source_col).statistics for i in range(metadata.num_row_groups)]
        rows = parquet.read_table(path, columns=list(columns), filters=[("source_id", "=", SOURCE_ID)]).to_pylist()
        for row in rows:
            row["source_id"] = str(row["source_id"])
        result["catalogs"][catalog] = {
            "source_id_min": str(min(s.min for s in limits)), "source_id_max": str(max(s.max for s in limits)),
            "partition_rows": metadata.num_rows, "matches": rows,
        }
    row, = result["catalogs"]["GaiaSource"]["matches"]
    ra, dec = REFERENCE_POSITION
    years = row["ref_epoch"] - REFERENCE_EPOCH
    ra_offset_mas = 3_600_000 * (row["ra"] - ra) * cos(radians(dec)) - years * row["pmra"]
    dec_offset_mas = 3_600_000 * (row["dec"] - dec) - years * row["pmdec"]
    distance = hypot(ra_offset_mas, dec_offset_mas) / 1000
    if distance > .05:
        raise ValueError(f"The Gaia row is {distance:.3f} arcsec from the WASP-4 reference position")
    result["offset_arcsec_at_common_epoch"] = distance
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("input_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_bytes())
    result = extract(manifest, args.input_directory)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
