#!/usr/bin/env python3
"""Fast exact point sets in Q(i, sqrt3, sqrt5, sqrt11).

A point x+iy is stored as a 16-tuple of integers (x over RADS, then y over RADS)
with a fixed global denominator DEN; i.e. coordinate = sum_k t[k]*sqrt(RADS[k])/DEN.
All unit pairs are found by a float spatial hash followed by an exact integer
check dx^2+dy^2 == 1 (as an element of the field, coefficientwise).
"""
import math
from fractions import Fraction as Q
from itertools import product
import qfield as F

RADS = (1, 3, 5, 11, 15, 33, 55, 165)
RIDX = {r: k for k, r in enumerate(RADS)}
DEN = 2 ** 10 * 3 ** 6
SQ = [math.sqrt(r) for r in RADS]
# product table: sqrt(RADS[a])*sqrt(RADS[b]) = c*sqrt(RADS[k])
MT = [[None] * 8 for _ in range(8)]
for a in range(8):
    for b in range(8):
        c, g = F.rmul(RADS[a], RADS[b])
        MT[a][b] = (c, RIDX[g])


def from_field(z):
    """(re, im) qfield pair -> int 16-tuple (asserts denominator divides DEN)."""
    out = [0] * 16
    for part in (0, 1):
        for r, v in z[part].items():
            w = v * DEN
            assert w.denominator == 1, (r, v)
            out[8 * part + RIDX[r]] = int(w)
    return tuple(out)


def to_field(t):
    return tuple({RADS[k]: Q(t[8 * p + k], DEN) for k in range(8) if t[8 * p + k]} for p in (0, 1))


def addp(p, q):
    return tuple(a + b for a, b in zip(p, q))


def subp(p, q):
    return tuple(a - b for a, b in zip(p, q))


def flt(t):
    return (sum(t[k] * SQ[k] for k in range(8)) / DEN, sum(t[8 + k] * SQ[k] for k in range(8)) / DEN)


def sq8(v):
    out = [0] * 8
    nz = [(k, x) for k, x in enumerate(v) if x]
    for a, x in nz:
        for b, y in nz:
            c, k = MT[a][b]
            out[k] += c * x * y
    return out


D2 = DEN * DEN


def is_unit(p, q):
    d = subp(q, p)
    s = sq8(d[:8])
    t = sq8(d[8:])
    return s[0] + t[0] == D2 and all(s[k] + t[k] == 0 for k in range(1, 8))


# generators (exact, from qfield)
W12 = ({3: Q(1, 2)}, {1: Q(1, 2)})            # e^{i pi/6}
W3S = ({33: Q(1, 6)}, {3: Q(1, 6)})           # half of arccos(5/6)
W4S = ({15: Q(1, 4)}, {1: Q(1, 4)})           # half of arccos(7/8)
W4H = ({1: Q(1, 4)}, {15: Q(1, 4)})           # arccos(1/4)
ONE = ({1: Q(1)}, {})


def cmul(p, q):
    return (F.sub(F.mul(p[0], q[0]), F.mul(p[1], q[1])), F.add(F.mul(p[0], q[1]), F.mul(p[1], q[0])))


def cpow(z, e):
    r = ONE
    b = z if e >= 0 else (z[0], F.neg(z[1]))
    for _ in range(abs(e)):
        r = cmul(r, b)
    return r


def direction(a, b, c):
    z = cmul(cmul(cpow(W12, a), cpow(W3S, b)), cpow(W4S, c))
    assert F.is_one(F.add(F.mul(z[0], z[0]), F.mul(z[1], z[1])))
    return from_field(z)


def unit_edges(points):
    """All exact unit pairs among a list of int 16-tuples. Returns (edges, near_misses)."""
    fl = [flt(p) for p in points]
    grid = {}
    for i, (x, y) in enumerate(fl):
        grid.setdefault((math.floor(x), math.floor(y)), []).append(i)
    edges = []
    near = 0
    for i, (x, y) in enumerate(fl):
        cx, cy = math.floor(x), math.floor(y)
        for gx in (cx - 1, cx, cx + 1):
            for gy in (cy - 1, cy, cy + 1):
                for j in grid.get((gx, gy), ()):
                    if j > i:
                        d2 = (fl[j][0] - x) ** 2 + (fl[j][1] - y) ** 2
                        if abs(d2 - 1) < 1e-6:
                            if is_unit(points[i], points[j]):
                                edges.append((i, j))
                            else:
                                near += 1
    return edges, near
