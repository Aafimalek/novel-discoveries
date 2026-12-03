"""Download the exact public research inputs listed in one or more manifests."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
from shutil import copyfileobj
from tempfile import NamedTemporaryFile
from urllib.parse import urlencode
from urllib.request import Request, urlopen


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def fetch(entry, destination):
    target = destination / entry["file"]
    if target.is_file() and digest(target) == entry["sha256"]:
        print(f"Verified {target.name}", flush=True)
        return
    temp = None
    try:
        url = entry.get("url")
        if url is None:
            url = "https://mast.stsci.edu/api/v0.1/Download/file?" + urlencode({"uri": entry["uri"]})
        request = Request(url, headers={"User-Agent": "novel-discoveries reproducibility"})
        with urlopen(request, timeout=180) as response, NamedTemporaryFile(dir=destination, delete=False) as stream:
            temp = Path(stream.name)
            copyfileobj(response, stream, length=1024 * 1024)
        if digest(temp) != entry["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {target.name}")
        temp.replace(target)
        print(f"Fetched and verified {target.name}", flush=True)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination", type=Path)
    cli.add_argument("manifests", type=Path, nargs="+")
    args = cli.parse_args()
    args.destination.mkdir(parents=True, exist_ok=True)
    for manifest in args.manifests:
        for entry in json.loads(manifest.read_bytes()):
            fetch(entry, args.destination)
