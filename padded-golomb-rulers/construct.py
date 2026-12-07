"""Construct dense rulers by cutting a prefix of Ariel Williams's AW schedule."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
import csv


def gap_schedule(b):
    cutoff = (1 + isqrt(1 + 8 * b)) // 2
    if cutoff * (cutoff - 1) // 2 < b:
        cutoff += 1
    half = (cutoff - 1) // 2
    even = int(cutoff % 2 == 0)
    center = half + 1
    gaps = []
    for a in range(half - 1 + even, 0, -1):
        if not even:
            gaps.append(center)
        for j in range(1, a + 1 - even):
            gaps.extend([center + a, center + even - j, center + a, center + j])
        if even:
            gaps.extend([center + a, center + 1 - a, center + a])
    if not even:
        gaps.append(center)
    gaps.extend([cutoff] * (cutoff - 1))
    return gaps[:b], cutoff


def certificate(b):
    gaps, k = gap_schedule(b)
    diameter = sum(gaps) - 2
    g = diameter - 2 * b + 2
    interval = (1 << (diameter + 1)) - 1
    cuts = [0, 2 * (k - 3), (k - 1) * (k - 2) // 2 + 1, *range(b)]
    for cut in dict.fromkeys(x % b for x in cuts):
        rotated = gaps[cut:] + gaps[:cut]
        holes = [x - 1 for x in accumulate(rotated[:-1])]
        marks = interval ^ sum(1 << h for h in holes)
        removable = marks & ~(1 | (1 << diameter))
        for d in range(1, 2 * b):
            count = (marks & (marks >> d)).bit_count()
            if count > g:
                break
            if count == g:
                removable &= (marks << d) | (marks >> d)
        else:
            if removable:
                deleted = (removable & -removable).bit_length() - 1
                return b, g, diameter, cut, deleted, " ".join(map(str, holes))
    raise ValueError(f"No joint certificate for b={b}")


if __name__ == "__main__":
    with Path(__file__).with_name("certificates.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["b", "g", "diameter", "cut", "deleted", "holes"])
        for b in range(4, 513):
            writer.writerow(certificate(b))
