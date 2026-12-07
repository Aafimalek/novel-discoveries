"""Independent checker. Read the holes and count pairs at every distance."""
import csv
from bisect import bisect_left, bisect_right
from itertools import chain, repeat
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_hole_counts(holes, diameter, cap):
    """A second calculation using omitted incidences and hole-pair distances."""
    holes = sorted(holes)
    last = diameter - cap  # larger distances have at most cap interval pairs
    pairs = [0] * (last + 1)
    for i, right in enumerate(holes):
        for left in holes[bisect_left(holes, right - last, 0, i):i]:
            pairs[right - left] += 1
    for d in range(1, last + 1):
        edge = bisect_left(holes, d) + len(holes) - bisect_right(holes, diameter - d)
        actual = diameter + 1 - d - 2 * len(holes) + edge + pairs[d]
        require(actual <= cap, f"hole-pair check at diameter={diameter}, d={d}")


def check(row, b):
    diameter, g, deleted = (int(row[key]) for key in ("diameter", "g", "deleted"))
    holes = list(map(int, row["holes"].split()))
    require(int(row["b"]) == b, f"missing or unordered b={b}")
    require(len(set(holes)) == len(holes) == b - 1, f"hole count at {b}")
    require(all(0 < h < diameter for h in holes), f"endpoint at {b}")
    require(0 < deleted < diameter and deleted not in holes, f"deletion at {b}")

    cheapest = chain.from_iterable(repeat(d, d - 1) for d in range(2, b + 2))
    lower_sum = sum(next(cheapest) for _ in range(b))
    require(diameter == lower_sum - 2 and g == lower_sum - 2 * b, f"lower bound at {b}")
    marks = (1 << (diameter + 1)) - 1
    for h in holes:
        marks ^= 1 << h
    for current, cap in [(marks, g), (marks ^ (1 << deleted), g - 1)]:
        require(current.bit_count() == cap + b, f"cardinality at {b}")
        for d in range(1, diameter + 1):
            require((current & (current >> d)).bit_count() <= cap,
                    f"excess multiplicity at b={b}, cap={cap}, d={d}")
    check_hole_counts(holes, diameter, g)
    check_hole_counts(holes + [deleted], diameter, g - 1)


if __name__ == "__main__":
    with Path(__file__).with_name("certificates.csv").open(newline="") as source:
        rows = list(csv.DictReader(source))
    require(len(rows) == 509, "incomplete certificate")
    for b, row in enumerate(rows, 4):
        check(row, b)
    print("VERIFIED: 509 thresholds and 509 one-below diameters, b=4..512")
    # Exercise the uniform implementation at its transition, including both
    # parities and every terminal count in the first analytic height.
    from witness import uniform_witness
    for b in range(497, 562):
        g, diameter, holes, reduced = uniform_witness(b)
        extra, = set(reduced).difference(holes)
        require(set(reduced) == set(holes) | {extra}, "unexpected deletion")
        check(dict(b=b, diameter=diameter, g=g, deleted=extra,
                   holes=" ".join(map(str, holes))), b)
    print("VERIFIED: uniform constructor at every prefix of height 16")
