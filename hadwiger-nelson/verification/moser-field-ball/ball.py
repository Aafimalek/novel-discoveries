#!/usr/bin/env python3
"""Exact unit-distance graph on an additive ball in Q(sqrt3, sqrt5, sqrt11).

Directions: products w6^a * w1^b * w3^c with w6 = e^{i pi/3},
w1 = e^{i arccos(5/6)} = (5 + i sqrt11)/6, w3 = e^{i arccos(7/8)} = (7 + i sqrt15)/8,
a in 0..5, b, c in {-1,0,1}.  Points: sums of at most K directions.
Edges: pairs whose difference is a direction (exact equality), plus an exact
check that every edge has squared length 1.  Writes a DIMACS k-colouring CNF.
"""
import argparse, hashlib, json
from fractions import Fraction as Q
from itertools import product

# field element: dict {squarefree radicand in {1,3,5,11,15,33,55,165}: Fraction}
RADS = [1, 3, 5, 11, 15, 33, 55, 165]
def mulrad(a, b):
    g = 1; c = 1
    for p in (3, 5, 11):
        ea = a % p == 0; eb = b % p == 0
        if ea and eb: c *= p
        elif ea or eb: g *= p
    return g, c  # sqrt(a)*sqrt(b) = c*sqrt(g)
def fadd(x, y):
    z = dict(x)
    for k, v in y.items():
        z[k] = z.get(k, 0) + v
        if z[k] == 0: del z[k]
    return z
def fneg(x): return {k: -v for k, v in x.items()}
def fmul(x, y):
    z = {}
    for a, u in x.items():
        for b, v in y.items():
            g, c = mulrad(a, b); z[g] = z.get(g, 0) + u * v * c
    return {k: v for k, v in z.items() if v != 0}
def key(x): return tuple(x.get(r, Q(0)) for r in RADS)
def cmul(p, q):  # complex product of (re, im) pairs
    return (fadd(fmul(p[0], q[0]), fneg(fmul(p[1], q[1]))), fadd(fmul(p[0], q[1]), fmul(p[1], q[0])))
def cadd(p, q): return (fadd(p[0], q[0]), fadd(p[1], q[1]))
def ckey(p): return key(p[0]) + key(p[1])
def conj(p): return (p[0], fneg(p[1]))

ONE = ({1: Q(1)}, {})
w6 = ({1: Q(1, 2)}, {3: Q(1, 2)})
w1 = ({1: Q(5, 6)}, {11: Q(1, 6)})
w3 = ({1: Q(7, 8)}, {15: Q(1, 8)})

def directions(E=1):
    out = {}
    for a, b, c in product(range(6), range(-E, E + 1), range(-E, E + 1)):
        z = ONE
        for _ in range(a): z = cmul(z, w6)
        for base, e in ((w1, b), (w3, c)):
            for _ in range(abs(e)): z = cmul(z, base if e > 0 else conj(base))
        n2 = fadd(fmul(z[0], z[0]), fmul(z[1], z[1]))
        assert n2 == {1: Q(1)}
        out[ckey(z)] = z
    return list(out.values())

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--k", type=int, default=2); ap.add_argument("--e", type=int, default=1)
    ap.add_argument("--colors", type=int, default=5); ap.add_argument("--cnf"); ap.add_argument("--graph")
    a = ap.parse_args()
    D = directions(a.e); zero = ({}, {})
    pts = {ckey(zero): zero}; frontier = [zero]
    for _ in range(a.k):
        nxt = []
        for p in frontier:
            for d in D:
                q = cadd(p, d); kq = ckey(q)
                if kq not in pts: pts[kq] = q; nxt.append(q)
        frontier = nxt
    keys = list(pts); index = {k: i for i, k in enumerate(keys)}
    edges = set()
    import math
    SQ = {r: math.sqrt(r) for r in RADS}
    fl = [(sum(float(v) * SQ[r] for r, v in pts[k][0].items()), sum(float(v) * SQ[r] for r, v in pts[k][1].items())) for k in keys]
    grid = {}
    for i, (x, y) in enumerate(fl): grid.setdefault((math.floor(x), math.floor(y)), []).append(i)
    for i, (x, y) in enumerate(fl):
        cx, cy = math.floor(x), math.floor(y)
        for gx in (cx - 1, cx, cx + 1):
            for gy in (cy - 1, cy, cy + 1):
                for j in grid.get((gx, gy), ()):
                    if j > i and abs((fl[j][0] - x) ** 2 + (fl[j][1] - y) ** 2 - 1) < 1e-9:
                        edges.add((i, j))  # exactness checked below
    for i, j in edges:  # exact unit-length check of every edge
        dx = fadd(pts[keys[j]][0], fneg(pts[keys[i]][0])); dy = fadd(pts[keys[j]][1], fneg(pts[keys[i]][1]))
        assert fadd(fmul(dx, dx), fmul(dy, dy)) == {1: Q(1)}
    n, m, c = len(keys), len(edges), a.colors
    print(f"directions {len(D)}, K={a.k}: {n} points, {m} unit edges")
    if a.graph:
        with open(a.graph, "w") as f:
            json.dump({"points": [[[str(x) for x in kk[:8]], [str(x) for x in kk[8:]]] for kk in keys],
                       "radicands": RADS, "edges": sorted(edges)}, f)
    if a.cnf:
        lines = [f"p cnf {n*c} {n + m*c + 1}"]
        for v in range(n): lines.append(" ".join(str(v*c + t + 1) for t in range(c)) + " 0")
        for i, j in sorted(edges):
            for t in range(c): lines.append(f"-{i*c+t+1} -{j*c+t+1} 0")
        lines.append(f"{0*c+1} 0")  # symmetry: origin gets colour 1
        data = "\n".join(lines) + "\n"
        open(a.cnf, "w").write(data)
        print("cnf sha256", hashlib.sha256(data.encode()).hexdigest())

if __name__ == "__main__":
    main()
