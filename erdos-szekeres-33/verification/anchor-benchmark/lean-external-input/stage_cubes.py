#!/usr/bin/env python3
"""Stage four exhaustive two-variable cubes of the exact ES33 input."""

import argparse
import hashlib
from itertools import product
import json
from pathlib import Path


TARGET_SHA = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("output", type=Path, help="directory that does not yet exist")
    args = parser.parse_args()
    original = args.target.read_bytes()
    if hashlib.sha256(original).hexdigest() != TARGET_SHA:
        raise SystemExit("wrong original ES33 target")
    header, body = original.split(b"\n", 1)
    if header != b"p cnf 37365 474144" or body.count(b"\n") != 474144 or not body.endswith(b"\n"):
        raise SystemExit("wrong original ES33 dimensions")
    args.output.mkdir()
    records = []
    for i, signs in enumerate(product((-1, 1), repeat=2)):
        units = [sign * atom for atom, sign in enumerate(signs, 1)]
        suffix = "".join(f"{literal} 0\n" for literal in units).encode("ascii")
        data = b"p cnf 37365 474146\n" + body + suffix
        path = args.output / f"cube-{i}.cnf"
        path.write_bytes(data)
        records.append({"file": path.name, "units": units, "sha256": hashlib.sha256(data).hexdigest()})
    manifest = {"parent_sha256": TARGET_SHA, "cubes": records}
    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
