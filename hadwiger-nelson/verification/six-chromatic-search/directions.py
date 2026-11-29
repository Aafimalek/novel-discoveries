#!/usr/bin/env python3
"""Express every edge direction of an exact graph as w6^a * w3^b * w4^c, where
w6 = e^{i pi/3}, w3 = (5+i sqrt11)/6, w4 = (7+i sqrt15)/8 (Polymath16 notation
omega_1, omega_3, omega_4), and also list point coordinates as Z-combinations.
"""
import json, sys
from itertools import product
import qfield as F

ONE = (F.const(1), {})
W6 = (F.const(F.Q(1, 2)), {3: F.Q(1, 2)})
W12 = ({3: F.Q(1, 2)}, F.const(F.Q(1, 2)))   # e^{i pi/6}
W3 = (F.const(F.Q(5, 6)), {11: F.Q(1, 6)})
W4 = (F.const(F.Q(7, 8)), {15: F.Q(1, 8)})
W4H = (F.const(F.Q(1, 4)), {15: F.Q(1, 4)})   # e^{i arccos(1/4)}
W3S = ({33: F.Q(1, 6)}, {3: F.Q(1, 6)})        # sqrt(w3): cos = sqrt(11/12)
W4S = ({15: F.Q(1, 4)}, F.const(F.Q(1, 4)))       # sqrt(w4): cos = sqrt(15/16)


def cmul(p, q):
    return (F.sub(F.mul(p[0], q[0]), F.mul(p[1], q[1])), F.add(F.mul(p[0], q[1]), F.mul(p[1], q[0])))


def conj(p):
    return (p[0], F.neg(p[1]))


def cpow(z, e):
    r = ONE
    b = z if e >= 0 else conj(z)
    for _ in range(abs(e)):
        r = cmul(r, b)
    return r


def ckey(p):
    return (F.canon(p[0]), F.canon(p[1]))


def table(E3, E4, base4=W4, base3=W3):
    t = {}
    for a, b, c in product(range(12), range(-E3, E3 + 1), range(-E4, E4 + 1)):
        z = cmul(cmul(cpow(W12, a), cpow(base3, b)), cpow(base4, c))
        t.setdefault(ckey(z), (a, b, c))
    return t


if __name__ == "__main__":
    import exact_graph as G
    from collections import Counter
    pts = G.load_points(sys.argv[1])
    E = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    edges, _, _ = G.unit_pairs(pts)
    for name, b3, base in (("w3s,w4", W3S, W4), ("w3s,w4s", W3S, W4S)):
        t = table(E, E, base, b3)
        dirs = Counter(); miss = 0
        for i, j in edges:
            z = (F.sub(pts[j][0], pts[i][0]), F.sub(pts[j][1], pts[i][1]))
            k = ckey(z)
            if k not in t:
                k = ckey((F.neg(z[0]), F.neg(z[1])))
            if k in t:
                a, b, c = t[k]; dirs[(b, c)] += 1
            else:
                miss += 1
        print(name, "edges", len(edges), "unexpressed", miss, "exponent pairs (b,c):count", sorted(dirs.items()))
