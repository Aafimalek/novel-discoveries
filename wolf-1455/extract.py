"""Convert the two ESA ZIP responses to per-transit flux vectors, in stable order."""

import csv
import io
import sys
import zipfile
from pathlib import Path
from urllib.request import urlopen

from check import IDS


def extract(tag, sid, blob, folder):
    rows = {}
    with zipfile.ZipFile(io.BytesIO(blob)) as archive:
        for name in archive.namelist():
            bins = list(csv.DictReader(archive.read(name).decode().splitlines()))
            tid = bins[0]["transit_id"]
            if len(bins) != 961 or tid in rows:
                raise ValueError(name)
            for i, r in enumerate(bins):
                if (
                    r["source_id"] != sid
                    or r["transit_id"] != tid
                    or abs(float(r["wavelength"]) - (846 + i * 0.025)) > 1e-6
                ):
                    raise ValueError((name, i))
            rows[tid] = [r["flux"] or "NaN" for r in bins]
    folder.mkdir(exist_ok=True, parents=True)
    with (folder / f"{tag}-flux.csv").open("w", newline="", encoding="ascii") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["source_id", "transit_id", *[f"f{i}" for i in range(961)]])
        for tid in sorted(rows, key=int):
            writer.writerow([sid, tid, *rows[tid]])
    print(tag, len(rows), "spectra")


if __name__ == "__main__":
    for tag, sid in zip("AB", IDS):
        url = (
            "https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_SPECTRUM_RVS"
            f"&ID={sid}&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv"
        )
        with urlopen(url, timeout=120) as source:
            extract(tag, sid, source.read(), Path(sys.argv[1]))
