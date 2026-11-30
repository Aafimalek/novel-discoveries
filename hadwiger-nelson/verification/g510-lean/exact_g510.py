#!/usr/bin/env python3
"""Check every G510 pair using integer coefficients and bind the pinned CNF."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import lcm
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "six-chromatic-search"))
import exact_graph as EG


VTX = "66defa1743e64073776ed4c6a2e9c496abbd4628bf7d973dcc07cf834ce35b37"
EDGE = "c6178b5a6ee12f9469d33f2cdac51e6e76b3cc6b39d3bd2358b0f97a894aac0a"
CNF = "402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9"

# Masks of the three primes 3, 5 and 11 index the basis.
BASIS = (1, 3, 5, 15, 11, 33, 55, 165)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def coefficient_pairs(points):
    """Return every unit pair in index order, without a floating filter."""
    basis_keys = set(BASIS)
    for point in points:
        for coordinate in point:
            if not coordinate.keys() <= basis_keys:
                raise ValueError("coordinate outside the expected radical field")
    denominator = lcm(*(v.denominator for p in points for xy in p for v in xy.values()))
    # Zero is wrapped as a Fraction so numerator extraction is uniform.
    packed = [tuple((xy.get(r, Fraction(0)) * denominator).numerator for xy in p for r in BASIS)
              for p in points]
    if len(set(packed)) != len(packed):
        raise ValueError("duplicate exact point")
    weight = BASIS + BASIS
    unit = denominator ** 2
    products = [(i, j, BASIS[i & j], i ^ j) for i, j in combinations(range(8), 2)]
    edges = []
    scalar_matches = 0
    for i, p in enumerate(packed):
        for j in range(i + 1, len(packed)):
            d = [a - b for a, b in zip(p, packed[j])]
            if sum(c * c * r for c, r in zip(d, weight)) != unit:
                continue
            scalar_matches += 1
            # sqrt(BASIS[i]) * sqrt(BASIS[j]) = BASIS[i&j] * sqrt(BASIS[i^j]).
            # Discard the common factor of two in each cross coefficient.
            others = [0] * 8
            for a, b, scalar, basis in products:
                others[basis] += scalar * (d[a] * d[b] + d[8 + a] * d[8 + b])
            if not any(others):
                edges.append((i, j))
    return edges, denominator, scalar_matches


def pinned_calibration(vtx, edge):
    if (digest(vtx), digest(edge)) != (VTX, EDGE):
        raise ValueError("G510 vertex or edge input hash differed")
    points = EG.load_points(vtx)
    exact, denominator, scalar_matches = coefficient_pairs(points)
    edge_set = set(exact)
    listed = []
    for row in Path(edge).read_text().splitlines():
        parts = row.split()
        if parts and parts[0] == "e":
            i, j = (int(v) - 1 for v in parts[1:])
            listed.append((min(i, j), max(i, j)))
    if len(points) != 510 or len(listed) != 2504 or set(listed) != edge_set:
        raise ValueError("the complete exact edge set differed from the pinned list")

    # Use the legacy traversal only for ordering the already-checked edge set.
    ordered, _, _ = EG.unit_pairs(points)
    if len(ordered) != len(exact) or set(ordered) != edge_set:
        raise ValueError("legacy order is missing an exact edge")
    triangle = tuple(EG.find_clique_seed(len(points), ordered, 4))
    if triangle != (0, 3, 4) or any(pair not in edge_set for pair in combinations(triangle, 2)):
        raise ValueError("expected pinned colour symmetry triangle")
    cnf = EG.cnf_text(len(points), ordered, 4, list(zip(triangle, range(3))))
    if sha256(cnf.encode("ascii")).hexdigest() != CNF:
        raise ValueError("encoded CNF differs from the pinned solver input")
    print(f"{len(points)} points; {len(points) * (len(points) - 1) // 2} unordered pairs; "
          f"common denominator {denominator}; {scalar_matches} scalar candidates; {len(exact)} exact edges")
    print(f"vertex SHA-256 {VTX}; edge SHA-256 {EDGE}")
    print(f"ordered triangle (0, 3, 4); four-colour CNF SHA-256 {CNF}")
    return points, ordered, cnf


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("vertices", type=Path)
    p.add_argument("edges", type=Path)
    p.add_argument("--cnf", type=Path)
    args = p.parse_args()
    _, _, output = pinned_calibration(args.vertices, args.edges)
    if args.cnf:
        args.cnf.write_bytes(output.encode("ascii"))
