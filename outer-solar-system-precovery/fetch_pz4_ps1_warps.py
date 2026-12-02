"""Fetch independent Pan-STARRS single-exposure cutouts listed by the CADC search."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path

from astropy.io import fits
import requests


CUTOUT = "https://ps1images.stsci.edu/cgi-bin/fitscut.cgi"


def retrieve(root, row):
    name = row["Image"]
    _, _, _, projection, subcell, _, band, exposure = name.split(".")
    params = {"ra": row["Object_RA"], "dec": row["Object_Dec"], "size": 240,
              "format": "fits", "red": f"/rings.v3.skycell/{projection}/{subcell}/{name}.fits"}
    request = requests.Request("GET", CUTOUT, params=params).prepare()
    file = root / (name + ".fits")
    result = {"file": file.name, "url": request.url, "cadc_mid_mjd": float(row["MJD"]),
              "exposure": exposure, "filter": band}
    try:
        if not file.exists():
            response = requests.get(request.url, timeout=(12, 35))
            response.raise_for_status()
            data = response.content
        else:
            data = file.read_bytes()
        with fits.open(BytesIO(data)) as hdus:
            image = next(hdu for hdu in hdus if hdu.data is not None)
            if image.data.ndim != 2 or min(image.data.shape) < 100:
                raise ValueError("Unexpected cutout shape")
            # The cutout service timestamps the output file, independently of MJD-OBS.
            image.header.remove("DATE", ignore_missing=True)
            stable = BytesIO()
            image.writeto(stable)
            data = stable.getvalue()
        file.write_bytes(data)
        result["sha256"] = sha256(data).hexdigest()
    except (OSError, ValueError, StopIteration, requests.RequestException) as error:
        result["error"] = str(error)
    print(file.name, result.get("sha256", result.get("error")), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cadc", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with args.cadc.open(encoding="utf-8", newline="") as table:
        rows = [row for row in csv.DictReader(table, delimiter="\t")
                if row["Telescope/Instrument"] == "Pan-STARRS1"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        records = list(pool.map(lambda row: retrieve(args.output, row), rows))
    (args.output / "ps1-warp-manifest.json").write_text(
        json.dumps(records, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
