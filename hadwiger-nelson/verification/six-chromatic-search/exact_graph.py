#!/usr/bin/env python3
"""Exact replay of a unit-distance graph given by Mathematica-style coordinates.

  exact_graph.py VTX [--edge EDGE] [--out graph.json] [--cnf k FILE] [--sym]

* parses every coordinate exactly into Q(sqrt2, sqrt3, sqrt5, sqrt7, sqrt11, sqrt13);
* checks the points are pairwise distinct (canonical exact keys);
* finds ALL unit-distance pairs: float prefilter |d^2-1| < 1e-6, then exact
  check dx^2+dy^2 == 1 for each candidate; it also exactly re-checks every
  pair with |d^2-1| < 1e-2 so a float error cannot hide an edge;
* if --edge is given, verifies each listed edge is exactly unit and compares
  with the complete set;
* writes a k-colouring DIMACS CNF (vertex/colour vars v*k+c+1).
"""
import argparse, hashlib, json, math, sys
import qfield as F


def load_points(path):
    pts = []
    with open(path) as f:
        for line in f:
            if line.strip():
                pts.append(F.parse_point(line))
    return pts


def unit_pairs(pts):
    fl = [(F.to_float(x), F.to_float(y)) for x, y in pts]
    grid = {}
    for i, (x, y) in enumerate(fl):
        grid.setdefault((math.floor(x), math.floor(y)), []).append(i)
    cand = []
    for i, (x, y) in enumerate(fl):
        cx, cy = math.floor(x), math.floor(y)
        for gx in (cx - 1, cx, cx + 1):
            for gy in (cy - 1, cy, cy + 1):
                for j in grid.get((gx, gy), ()):
                    if j > i:
                        d2 = (fl[j][0] - x) ** 2 + (fl[j][1] - y) ** 2
                        if abs(d2 - 1) < 1e-2:
                            cand.append((i, j, d2))
    edges = []
    near = 0
    for i, j, d2 in cand:
        dx = F.sub(pts[j][0], pts[i][0])
        dy = F.sub(pts[j][1], pts[i][1])
        ex = F.is_one(F.add(F.mul(dx, dx), F.mul(dy, dy)))
        if ex:
            assert abs(d2 - 1) < 1e-9
            edges.append((i, j))
        elif abs(d2 - 1) < 1e-6:
            near += 1
    return edges, near, len(cand)


def cnf_text(n, edges, k, fixed=()):
    cl = []
    for v in range(n):
        cl.append(" ".join(str(v * k + c + 1) for c in range(k)) + " 0")
    for i, j in edges:
        for c in range(k):
            cl.append("-%d -%d 0" % (i * k + c + 1, j * k + c + 1))
    for v, c in fixed:
        cl.append("%d 0" % (v * k + c + 1))
    return "p cnf %d %d\n" % (n * k, len(cl)) + "\n".join(cl) + "\n"


def find_clique_seed(n, edges, k):
    """A triangle (or edge) to fix colours 0,1,2 -- sound by colour symmetry."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j); adj[j].add(i)
    for i, j in edges:
        common = adj[i] & adj[j]
        if common:
            return [i, j, min(common)][:k]
    return [edges[0][0], edges[0][1]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("vtx")
    ap.add_argument("--edge")
    ap.add_argument("--out")
    ap.add_argument("--cnf", nargs=2, metavar=("K", "FILE"))
    a = ap.parse_args()
    raw = open(a.vtx, "rb").read()
    print("vtx sha256", hashlib.sha256(raw).hexdigest())
    pts = load_points(a.vtx)
    n = len(pts)
    keys = {(F.canon(x), F.canon(y)) for x, y in pts}
    assert len(keys) == n, "duplicate points"
    rad = sorted({r for x, y in pts for r in list(x) + list(y)})
    print("points", n, "(pairwise distinct, exact)")
    print("radicands used", rad)
    edges, near, cand = unit_pairs(pts)
    print("exact unit pairs", len(edges), "(candidates re-checked exactly: %d, near-misses: %d)" % (cand, near))
    if a.edge:
        listed = []
        for line in open(a.edge):
            p = line.split()
            if p and p[0] == "e":
                i, j = int(p[1]) - 1, int(p[2]) - 1
                listed.append((min(i, j), max(i, j)))
        print("edge sha256", hashlib.sha256(open(a.edge, "rb").read()).hexdigest())
        for i, j in listed:
            dx = F.sub(pts[j][0], pts[i][0]); dy = F.sub(pts[j][1], pts[i][1])
            assert F.is_one(F.add(F.mul(dx, dx), F.mul(dy, dy))), (i, j)
        sl, se = set(listed), set(edges)
        print("listed edges", len(listed), "distinct", len(sl), "all exactly unit; listed==complete:", sl == se,
              "missing-from-list", len(se - sl))
    if a.out:
        json.dump({"radicands": rad,
                   "points": [[F.fmt(x), F.fmt(y)] for x, y in pts],
                   "edges": edges}, open(a.out, "w"))
    if a.cnf:
        k = int(a.cnf[0])
        seed = find_clique_seed(n, edges, k)
        txt = cnf_text(n, edges, k, [(v, c) for c, v in enumerate(seed)])
        open(a.cnf[1], "w", newline="\n").write(txt)
        print("cnf", a.cnf[1], "k", k, "fixed", seed, "sha256", hashlib.sha256(txt.encode()).hexdigest())


if __name__ == "__main__":
    main()
