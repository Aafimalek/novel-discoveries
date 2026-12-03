"""Extract Gaia DR4 one-orbit and multiple-orbit published solution rows."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

import pyarrow.parquet as pq

from acquire import SOURCES

BASE = "https://cdn.gea.esac.esa.int/Gaia/gdr4/Non-single_stars"
REGIONS = {"hd111232": "A02201", "hd175167": "B020"}
TABLES = ("NssTwoBodyOrbit", "NssMultipleOrbits", "NssAccelerationAstro")
FIELDS = ("solution_id", "solution_type", "subtype", "period", "period_error", "eccentricity",
          "eccentricity_error", "inclination", "inclination_error", "semi_major_axis",
          "semi_major_axis_error", "astrometric_n_obs_al", "astrometric_n_good_obs_al",
          "acceleration_ra", "acceleration_dec", "acceleration_ra_error", "acceleration_dec_error")


def extract(inputs):
    inputs.mkdir(parents=True, exist_ok=True)
    result = {}
    for star, source_id in SOURCES.items():
        region = REGIONS[star]
        result[star] = {}
        for table in TABLES:
            name = f"{table}_{region}_001_001.parquet"
            url = f"{BASE}/{table}/data/region={region}/sector_001/{name}"
            path = inputs/name
            if not path.exists():
                with urlopen(url, timeout=90) as response:
                    content = response.read()
                if not content.startswith(b"PAR1"):
                    raise ValueError(f"Wrong response for {name}")
                path.write_bytes(content)
            parquet = pq.ParquetFile(path)
            fields = [col for col in FIELDS if col in parquet.schema.names]
            matched = pq.read_table(path, columns=fields, filters=[("source_id", "=", source_id)])
            result[star][table] = {
                "url": url, "sha256": sha256(path.read_bytes()).hexdigest(),
                "partition_count": parquet.metadata.num_rows,
                "rows": [{k: v for k, v in row.items() if v is not None} for row in matched.to_pylist()],
            }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parquet_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(extract(args.parquet_directory), indent=2, sort_keys=True)+"\n",
                           encoding="ascii", newline="\n")
