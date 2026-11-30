#!/usr/bin/env python3
"""Audit the ordered sign classes of one-point deletions of the pinned witness."""

from collections import defaultdict
import csv
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WITNESS_SHA = "f72c754dbfddf61cf8382ba00a2652a82bcb083b4d75fc56b2ef0bf361c124f3"
SWEEP_SHA = "18855f7772b8ff825da6e4b49a46ded3296bc547fca027dc1a5be5205fc57b34"


def read_pinned(path, expected):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"unexpected bytes in {path.name}")
    print(f"{expected}  {path.name} (LF)")
    return data


def sign(area):
    if area == 0:
        raise ValueError("collinear witness triple")
    return int(area > 0)


def translated_area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def signature_from_polygon(points):
    """Independent loop and shoelace determinant for each retained triple."""
    rows = bytearray()
    for i, (x1, y1) in enumerate(points):
        for j in range(i + 1, len(points)):
            x2, y2 = points[j]
            for k in range(j + 1, len(points)):
                x3, y3 = points[k]
                rows.append(sign(x1*y2 + x2*y3 + x3*y1 - x2*y1 - x3*y2 - x1*y3))
    return bytes(rows)


def main():
    source = HERE.parent / "extension32" / "points.csv"
    data = read_pinned(source, WITNESS_SHA)
    reader = csv.reader(data.decode("ascii").splitlines())
    if next(reader) != ["x", "y"]:
        raise ValueError("unexpected point header")
    points = [tuple(map(int, line)) for line in reader]
    if len(points) != 32 or any(a[0] >= b[0] for a, b in zip(points, points[1:])):
        raise ValueError("invalid witness order")
    signed_triples = [(i, j, k, sign(translated_area(points[i], points[j], points[k])))
                      for i, j, k in combinations(range(len(points)), 3)]
    groups = defaultdict(list)
    for deleted in range(len(points)):
        signature = bytes(s for i, j, k, s in signed_triples if deleted not in (i, j, k))
        if len(signature) != 4495 or signature != signature_from_polygon(points[:deleted] + points[deleted+1:]):
            raise ValueError(f"the two exact orientation replays disagree on deletion {deleted}")
        groups[signature].append(deleted)
    if len(groups) != 9:
        raise ValueError("unexpected number of ordered sign classes")
    for signature, deletions in groups.items():
        print(f"{sha256(signature).hexdigest()}  {','.join(map(str, deletions))}")

    covered, = (deletions for deletions in groups.values() if 15 in deletions)
    if covered != [12, 13, 14, 15]:
        raise ValueError("the checked deletion-15 class changed")
    data = read_pinned(HERE / "delete15.jsonl", SWEEP_SHA)
    rows = [json.loads(line) for line in data.splitlines()]
    expected = {f"15-{i}-{j}" for i, j in combinations(range(33), 2)}
    if (len(rows) != len(expected) or {row["slice"] for row in rows} != expected
            or any((row["kissat_exit"], row["checked"]) != (20, "both") for row in rows)):
        raise ValueError("deletion-15 sweep is missing an independently checked slice")
    print(f"Two determinant calculations agree on {32 * 4495} orientations.")
    print(f"{len(rows)} checked formulas transport to {len(rows) * len(covered)} labelled slices.")


if __name__ == "__main__":
    main()
