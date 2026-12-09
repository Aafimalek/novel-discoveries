"""Construct the two optimal rulers for a requested b; output their hole sets."""
import argparse
import csv
from itertools import accumulate
import json
from pathlib import Path

from construct import gap_schedule


def uniform_witness(b):
    if b < 1:
        raise ValueError("b must be positive")
    if b <= 3:
        # At b=3 the two small witnesses need not be nested.
        return {1: (1, 1, [], None), 2: (1, 3, [1], None),
                3: (2, 6, [2, 4], [1, 3, 4])}[b]
    if b <= 496:
        with Path(__file__).with_name("certificates.csv").open(newline="") as source:
            row = next(r for r in csv.DictReader(source) if int(r["b"]) == b)
        holes = list(map(int, row["holes"].split()))
        return int(row["g"]), int(row["diameter"]), holes, sorted(holes + [int(row["deleted"])])
    gaps, k = gap_schedule(b)
    h = (k-1)//2
    t = b - (k-1)*(k-2)//2
    cut = b-1 if t >= 2 else (2*(k-3) if k % 2 else 0)
    rotated = gaps[cut:] + gaps[:cut]
    diameter = sum(rotated)-2
    holes = [s-1 for s in accumulate(rotated[:-1])]
    forbidden = set(holes)
    for i, left in enumerate(holes):
        # Six gaps span strictly more than 6h.
        for right in holes[i+1:i+6]:
            if right-left <= 6*h and (left+right) % 2 == 0:
                forbidden.add((left+right)//2)
    x = next(x for x in range(3*h+1, diameter-3*h) if x not in forbidden)
    return diameter-2*b+2, diameter, holes, sorted(holes + [x])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int)
    b = parser.parse_args().b
    g, diameter, holes, one_below = uniform_witness(b)
    print(json.dumps(dict(b=b, threshold=g, diameter=diameter, holes=holes,
                          one_below_holes=one_below)))
