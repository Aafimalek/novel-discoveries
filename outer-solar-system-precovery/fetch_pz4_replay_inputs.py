"""Download the public FITS inputs for the 2023 PZ4 analysis and check their hashes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

import requests


def fetch(root, entry):
    path = root/entry["file"]
    if path.is_file() and sha256(path.read_bytes()).hexdigest() == entry["sha256"]:
        return
    with requests.get(entry["url"], timeout=(15, 90)) as response:
        response.raise_for_status()
        content = response.content
    if (path.suffix==".fits" and not content.startswith(b"SIMPLE")) or sha256(content).hexdigest()!=entry["sha256"]:
        raise ValueError(f"Archive provenance check failed for {path.name}")
    path.write_bytes(content)
    print(f"Verified {path.name}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    manifest = json.loads((args.root/"pz4-fits-inputs.json").read_bytes())
    with ThreadPoolExecutor(2) as pool:
        for _ in pool.map(lambda entry: fetch(args.root, entry), manifest):
            pass
