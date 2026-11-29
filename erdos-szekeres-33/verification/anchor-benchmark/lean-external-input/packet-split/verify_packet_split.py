#!/usr/bin/env python3
"""Independently bind the ordered cubes and replay the checked exclusions."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import subprocess


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("target", type=Path)
    p.add_argument("cubes", type=Path)
    p.add_argument("lrat_check", type=Path)
    a = p.parse_args()
    target = a.target.read_bytes()
    expected_parent = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
    manifest = json.loads((a.cubes / "manifest.json").read_bytes())
    if not sha(target) == expected_parent == manifest["parent_sha256"]:
        raise ValueError("parent digest mismatch")
    parent_rows = target.splitlines()[1:]
    if len(parent_rows) != 474144:
        raise ValueError("wrong ordered body size")
    for receipt in manifest["packet_rows"]:
        row = parent_rows[receipt["id"] - 1]
        if list(map(int, row.split())) != receipt["clause"] + [0]:
            raise ValueError("packet index mismatch")
    variables = [245, 255, 420, 3585]
    if variables != manifest["variables"]:
        raise ValueError("wrong split variables")
    expected_units = set(itertools.product(*[(-i, i) for i in variables]))
    seen = set()
    verified = 0
    print(f"Independent checker binary SHA-256 {sha(a.lrat_check.read_bytes())}")
    for c in manifest["cubes"]:
        cnf = a.cubes / (c["name"] + ".cnf")
        proof = a.cubes / (c["name"] + ".lrat")
        data = cnf.read_bytes()
        units = tuple(c["units"])
        if units in seen or units not in expected_units or sha(data) != c["cnf_sha256"]:
            raise ValueError("duplicate, noncovering or hash-mismatched cube")
        seen.add(units)
        rows = data.splitlines()
        if rows[0] != b"p cnf 37365 474148" or rows[1:-4] != parent_rows or len(rows) != 474149:
            raise ValueError("cube is missing an ordered original parent row")
        suffix = [list(map(int, x.split())) for x in rows[-4:]]
        if suffix != [[i, 0] for i in units]:
            raise ValueError("wrong cube units")
        if c["conflict_lrat_sha256"] is not None:
            if sha(proof.read_bytes()) != c["conflict_lrat_sha256"]:
                raise ValueError("proof digest mismatch")
            proc = subprocess.run([str(a.lrat_check.resolve()), cnf, proof], capture_output=True,
                                  text=True, check=True, timeout=20)
            if "c VERIFIED" not in proc.stdout.splitlines():
                raise ValueError("independent checker did not verify the refutation")
            print(f"{c['name']}: c VERIFIED")
            verified += 1
    if seen != expected_units or verified != 8:
        raise ValueError("wrong exhaustive partition or exclusion count")
    print(f"Verified 16 ordered cube inputs and {verified} independent LRAT exclusions.")


if __name__ == "__main__":
    main()
