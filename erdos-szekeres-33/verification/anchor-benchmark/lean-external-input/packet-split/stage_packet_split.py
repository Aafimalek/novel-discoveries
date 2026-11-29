#!/usr/bin/env python3
"""Split the pinned ES33 target on one spread quartet's four orientations."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path


TARGET_SHA = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
QUARTET = (0, 10, 21, 31)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(literals):
    return (" ".join(map(str, (*literals, 0))) + "\n").encode("ascii")


def stage(target, output):
    original = target.read_bytes()
    if sha(original) != TARGET_SHA:
        raise ValueError("unexpected parent input")
    first, body = original.split(b"\n", 1)
    rows = body.splitlines(keepends=True)
    if first != b"p cnf 37365 474144" or len(rows) != 474144 or not body.endswith(b"\n"):
        raise ValueError("unexpected parent dimensions")
    index = {triple: i for i, triple in enumerate(itertools.combinations(range(32), 3), 1)}
    points = [index[q] for q in itertools.combinations(QUARTET, 3)]
    p, q, r, s = points
    packet = [(-p, -s, q), (-q, -s, r), (-p, -r, q),
              (p, s, -q), (q, s, -r), (p, r, -q)]
    encoded_packet = [encoded(row) for row in packet]
    starts = [i for i, row in enumerate(rows)
              if row == encoded_packet[0] and rows[i:i + 6] == encoded_packet]
    if len(starts) != 1:
        raise ValueError("expected one literal-identical six-row parent packet")
    start = starts[0]

    output.mkdir()
    manifest = {"parent_sha256": TARGET_SHA, "quartet": QUARTET, "variables": points,
                "packet_rows": [{"id": start + i + 1, "clause": row}
                                for i, row in enumerate(packet)], "cubes": []}
    for choices in itertools.product((False, True), repeat=4):
        tag = "".join(str(int(b)) for b in choices)
        name = f"cube-{tag}"
        units = tuple(a if sign else -a for a, sign in zip(points, choices, strict=True))
        rejected = [i for i, row in enumerate(packet)
                    if all(-lit in units for lit in row)]
        cube = b"p cnf 37365 474148\n" + body + b"".join(encoded([unit]) for unit in units)
        proof = None
        if rejected:
            # The four added original units falsify the indicated parent clause.
            row_id = start + rejected[0] + 1
            proof = encoded([474149, 0, 474145, 474146, 474147, 474148, row_id])
            (output / f"{name}.lrat").write_bytes(proof)
        (output / f"{name}.cnf").write_bytes(cube)
        manifest["cubes"].append({"name": name, "units": units, "cnf_sha256": sha(cube),
                                  "conflict_lrat_sha256": sha(proof) if proof else None})
    if sum(row["conflict_lrat_sha256"] is not None for row in manifest["cubes"]) != 8:
        raise ValueError("unexpected quartet truth table")
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Quartet {QUARTET}, variables {points}, parent row IDs {start + 1}–{start + 6}")
    print("16 exhaustive four-unit cubes. 8 have explicit one-addition LRAT refutations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    stage(args.target, args.output)
