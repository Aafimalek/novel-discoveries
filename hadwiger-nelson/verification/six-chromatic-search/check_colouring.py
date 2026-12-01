#!/usr/bin/env python3
"""Solver-independent check of a colouring of an exact point set.

  check_colouring.py WITNESS.json[.gz]

The witness holds "points" (exact coordinates as {radicand: "p/q"} dicts for x
and y) and "colours".  This checker parses the coordinates with qfield (exact
Fractions, no integer encoding shared with ring.py), recomputes *all*
unit-distance pairs itself (exact_graph.unit_pairs: float candidates with a
1e-2 window, each decided by exact field arithmetic), and verifies that no
unit pair is monochromatic.  It prints point/edge counts and the colour count.
"""
import gzip, json, sys
from fractions import Fraction as Q
import exact_graph as EG


def main():
    path = sys.argv[1]
    op = gzip.open if path.endswith(".gz") else open
    w = json.load(op(path, "rt"))
    pts = [tuple({int(r): Q(v) for r, v in c.items()} for c in p) for p in w["points"]]
    col = w["colours"]
    assert len(col) == len(pts)
    keys = {(tuple(sorted(x.items())), tuple(sorted(y.items()))) for x, y in pts}
    assert len(keys) == len(pts), "duplicate points"
    edges, near, cand = EG.unit_pairs(pts)
    bad = [(i, j) for i, j in edges if col[i] == col[j]]
    print("points %d, exact unit pairs %d (candidates %d), colours used %d, monochromatic edges %d"
          % (len(pts), len(edges), cand, len(set(col)), len(bad)))
    assert not bad
    print("OK: proper %d-colouring" % len(set(col)))


if __name__ == "__main__":
    main()
