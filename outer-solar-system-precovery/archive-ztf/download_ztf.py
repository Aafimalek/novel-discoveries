"""Retrieve IRSA difference-image cutouts at the MOST ephemeris positions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from time import sleep

import requests
from astropy.table import Table

BASE = "https://irsa.ipac.caltech.edu/ibe/data/ztf/products/sci"


def product(row):
    stamp = str(row["filefracday"])
    path = f"{stamp[:4]}/{stamp[4:8]}/{stamp[8:]}"
    key = (f"ztf_{stamp}_{row['field']:06d}_{row['filtercode']}"
           f"_c{row['ccdid']:02d}_{row['imgtypecode']}_q{row['qid']}")
    return key, f"{BASE}/{path}/{key}_scimrefdiffimg.fits.fz"


def download(table, folder, reference):
    folder.mkdir(parents=True, exist_ok=True)
    rows = {product(row)[0]: row for row in Table.read(table, format="ascii.ipac")}
    if reference is not None:
        receipt = json.loads(reference.read_bytes())
        keys = {Path(row["file"]).stem for row in receipt["exposures"]+receipt["rejected"]}
        rows = {key: rows[key] for key in sorted(keys)}

    def fetch(row):
        key, url = product(row)
        destination = folder / f"{key}.fits"
        if destination.exists():
            return key, "cached"
        params = {"center": f"{row['ra_obj']},{row['dec_obj']}",
                  "size": "120arcsec", "gzip": "false"}
        for delay in (0, 2, 6):
            sleep(delay)
            try:
                response = requests.get(url, params=params, timeout=(8, 24))
                status = str(response.status_code)
                if response.ok and response.content.startswith(b"SIMPLE  ="):
                    destination.write_bytes(response.content)
                    return key, "ok"
                if response.status_code in {400, 404}:
                    break
            except requests.RequestException as error:
                status = type(error).__name__
        return key, status

    with ThreadPoolExecutor(max_workers=8) as pool:
        for key, status in pool.map(fetch, rows.values()):
            print(key, status, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    download(args.table, args.folder, args.reference)
