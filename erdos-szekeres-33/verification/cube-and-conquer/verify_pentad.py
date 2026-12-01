#!/usr/bin/env python3
"""Independently bind exact pentad inputs and replay each listed unit conflict."""
import argparse
import hashlib
from itertools import combinations
import json
from math import comb
from pathlib import Path

from verify_tree import read_paths, verify_paths

PARENT_SHA = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
N = 37365
M = 474144
CANONICAL = ("0000", "0001", "0011", "0111", "1111")
BASE_VARS = (245, 255, 420, 3585)
PENTAD = (0, 10, 16, 21, 31)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rank(i, j, k):
    return (1 + sum(comb(31 - a, 2) for a in range(i))
            + sum(31 - b for b in range(i + 1, j)) + k - j - 1)


def verify_rup(clause_at, hint_ids):
    assigned = set()
    for offset, index in enumerate(hint_ids):
        row = clause_at[index]
        if any(literal in assigned for literal in row):
            raise ValueError(f"hint {index} names a satisfied clause")
        unset = [literal for literal in row if -literal not in assigned]
        if not unset and offset == len(hint_ids) - 1:
            return
        if len(unset) != 1:
            raise ValueError(f"hint {index} neither propagates nor is the final conflict")
        assigned.add(unset[0])
    raise ValueError("trace has no final conflict")


def append_units(base, path):
    _, body = base.split(b"\n", 1)
    return (f"p cnf {N} {M+4+len(path)}\n".encode("ascii") + body
            + b"".join(f"{x} 0\n".encode("ascii") for x in path))


def verify(parent, directory):
    data = parent.read_bytes()
    manifest = json.loads((directory / "manifest.json").read_bytes())
    if not sha(data) == manifest["parent_sha256"] == PARENT_SHA:
        raise ValueError("parent digest mismatch")
    header, body = data.split(b"\n", 1)
    rows = body.splitlines()
    if header != b"p cnf 37365 474144" or len(rows) != M:
        raise ValueError("parent dimensions changed")
    new = tuple(rank(*triple) for triple in combinations(PENTAD, 3) if 16 in triple)
    if tuple(manifest["pentad"]) != PENTAD or tuple(manifest["new_vars"]) != new:
        raise ValueError("wrong pentad or additional orientation IDs")
    if tuple(manifest["quartet_vars"]) != BASE_VARS:
        raise ValueError("wrong canonical quartet IDs")
    packet_db = {}
    for index, lits in manifest["packet_rows"]:
        if not 1 <= index <= M or index in packet_db:
            raise ValueError("invalid packet row index")
        actual = tuple(map(int, rows[index - 1].split()))
        if actual != (*lits, 0) or len(lits) != 3:
            raise ValueError(f"wrong parent row {index}")
        packet_db[index] = tuple(lits)
    if len(packet_db) != 30:
        raise ValueError("wrong number of packet rows")
    if tuple(item["bits"] for item in manifest["cubes"]) != CANONICAL:
        raise ValueError("wrong canonical partition")
    all_count = 0
    closed_count = 0
    for cube in manifest["cubes"]:
        bits = cube["bits"]
        raw = (directory / f"cube-{bits}.cnf").read_bytes()
        root = tuple((1 if b == "1" else -1) * x for x, b in zip(BASE_VARS, bits, strict=True))
        expected = (b"p cnf 37365 474148\n" + body
                    + b"".join(f"{l} 0\n".encode("ascii") for l in root))
        if raw != expected or sha(raw) != cube["cnf_sha256"] or root != tuple(cube["root"]):
            raise ValueError(f"cube {bits} does not preserve the exact parent")
        leaves = directory / f"cube-{bits}.leaves"
        if sha(leaves.read_bytes()) != cube["leaves_sha256"]:
            raise ValueError("leaf file digest mismatch")
        paths = read_paths(leaves, N)
        verify_paths(paths)
        if paths != [tuple(leaf["path"]) for leaf in cube["leaves"]]:
            raise ValueError("leaf file disagrees with proof manifest")
        verified = 0
        flags = [line.endswith(" c rup") for line in leaves.read_text(encoding="ascii").splitlines()]
        for path, leaf, flagged in zip(paths, cube["leaves"], flags, strict=True):
            if tuple(map(abs, path)) != new[:len(path)]:
                raise ValueError(f"leaf has a wrong decision at {path}")
            hints = leaf["rup_hints"]
            if flagged != (hints is not None):
                raise ValueError("leaf flag disagrees with proof manifest")
            if hints is None:
                if len(path) != len(new):
                    raise ValueError("open leaf is not at the chosen depth")
                continue
            units = {i: (v,) for i, v in enumerate(root + path, M + 1)}
            if hints[:len(units)] != list(units):
                raise ValueError("RUP does not start with the exact units")
            if any(i not in packet_db for i in hints[len(units):]):
                raise ValueError("RUP references a row outside the pinned packet")
            verify_rup(packet_db | units, hints)
            verified += 1
        all_count += len(paths)
        closed_count += verified
        print(f"{bits}: exact ordered root, complete tree, {verified} packet RUP, {len(paths)-verified} open")
    print(f"{all_count} leaves, {closed_count} packet-RUP, {all_count-closed_count} open across five roots")
    return manifest


def extract(directory, manifest, bits, leaf_number, output):
    roots = {item["bits"]: item for item in manifest["cubes"]}
    if bits not in roots or not 1 <= leaf_number <= len(roots[bits]["leaves"]):
        raise ValueError("unknown pentad leaf")
    leaf = roots[bits]["leaves"][leaf_number - 1]
    path = leaf["path"]
    target = append_units((directory / f"cube-{bits}.cnf").read_bytes(), path)
    output.mkdir()
    (output / "leaf.cnf").write_bytes(target)
    print(f"leaf {bits}:{leaf_number} DIMACS SHA-256 {sha(target)}")
    if leaf["rup_hints"] is not None:
        fields = (M + 4 + len(path) + 1, 0, *leaf["rup_hints"], 0)
        lrat = " ".join(map(str, fields)).encode("ascii") + b"\n"
        (output / "leaf.lrat").write_bytes(lrat)
        print(f"leaf {bits}:{leaf_number} explicit LRAT SHA-256 {sha(lrat)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--extract", nargs=3, metavar=("BITS", "LEAF", "NEW_DIR"))
    args = parser.parse_args()
    manifest = verify(args.parent, args.directory)
    if args.extract:
        bits, number, out = args.extract
        extract(args.directory, manifest, bits, int(number), Path(out))


if __name__ == "__main__":
    main()
