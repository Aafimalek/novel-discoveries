#!/usr/bin/env python3
"""Exact degree-one CNF (`DegOneCNF.degOneCNF`) for size-17 Euler arrangements.

usage: degone.py OUT.cnf [--pins SPEC] [--recipes OUT.json]

Rows are emitted block by block in the physical order of the Lean definition
`LatinGap.PairEncoding.DegreeOne.degOneCNF pins`.  Every row carries a recipe
(block name, parameters, index in block), so a solver core can be mapped back
to Lean membership witnesses.  Numbering: words 1..1296, pairs 1297..1512,
support AMO counters 1513..9072, first-projection counter 9073..9718, degree
thresholds 9719..9886 (identical to the archived order-17 encoders), degree-excess
counters 9887..11558 (group g: 9887+418g, two 209-state grids).

SPEC is a comma list of signed threshold literals `g.a.d` / `-g.a.d`, each
emitted as a unit row (the case block), e.g. `1.0.2,-1.0.3`.
"""
import argparse
import json
from itertools import combinations, product

CP = list(combinations(range(4), 2))


def wordNum(w): return 1 + sum(a * 6 ** (3 - g) for g, a in enumerate(w))
def pNum(i, j, a, b):
    if i > j: i, j, a, b = j, i, b, a
    return 1297 + 36 * CP.index((i, j)) + 6 * a + b
def dNum(g, a, d): return 9719 + 7 * (6 * g + a) + d
def excessBase(g): return 9887 + 418 * g
def partner(g): return 1 if g == 0 else 0
def adj(g, a, b): return pNum(g, partner(g), a, b)


def ctrRow(m, k, base, idx, sign, r):
    l = lambda i: (-1 if sign else 1) * idx(i)
    s = lambda r, j, pos: (1 if pos else -1) * (base + (2 * j + r if r < 2 else k * r + j))
    out = [[l(r), s(r, 0, True)]]
    for j in range(k):
        if r + 1 < m: out += [[s(r, j, False), s(r + 1, j, True)]]
        if j + 1 < k: out += [[l(r + j + 1), s(r, j, False), s(r, j + 1, True)]]
        else: out += [[l(r + k), s(r, j, False)]]
    return out


def support(p):
    i, j = CP[p // 36]
    a, b = (p // 6) % 6, p % 6
    free = [g for g in range(4) if g not in (i, j)]
    def w(t):
        x = [0] * 4
        x[i] = a; x[j] = b; x[free[0]] = t // 6; x[free[1]] = t % 6
        return wordNum(x)
    pair = 1297 + p
    return ([[-pair] + [w(t) for t in range(36)]] + [[-w(t), pair] for t in range(36)]
            + [c for r in range(35) for c in ctrRow(35, 1, 1513 + 35 * p, w, True, r)])


def candidate(i):
    w = [i // 6 ** (3 - g) % 6 for g in range(4)]
    return [pNum(a, b, w[a], w[b]) for a, b in CP]


def degree_rows(g, a, bits):
    """`degreeRow 1 g a (degreePattern bits)`."""
    pat = [(bits >> (5 - j)) & 1 for j in range(6)]
    cs = [(-1 if z else 1) * adj(g, a, j) for j, z in enumerate(pat)]
    m = sum(pat)
    if m >= 1 and (m == 1 if g == a == 0 else True):
        return [cs + [(1 if d <= m else -1) * dNum(g, a, d)] for d in range(1, 7)]
    return [cs]


def opposite(i, j, o):
    k, l = [g for g in range(4) if g not in (i, j)]
    return (k, l) if o == 0 else (l, k)


def rect_plain(cpi, o, a, b, c, dx, dy):
    """Unused (i,a)-(j,b) of degrees <= dx, <= dy; c an unblocked label in h:
    then freq(h,c) >= 6-dx-dy."""
    i, j = CP[cpi]; h, k = opposite(i, j, o)
    return [pNum(i, j, a, b), pNum(i, h, a, c), pNum(j, h, b, c),
            dNum(i, a, dx + 1), dNum(j, b, dy + 1), dNum(h, c, 6 - dx - dy)]


def rect_shared(cpi, o, a, b, c, dx, dy, t):
    """As `rect_plain`, with a common used neighbor t in k: freq(h,c) >= 7-dx-dy."""
    i, j = CP[cpi]; h, k = opposite(i, j, o)
    return [pNum(i, j, a, b), pNum(i, h, a, c), pNum(j, h, b, c),
            dNum(i, a, dx + 1), dNum(j, b, dy + 1),
            -pNum(i, k, a, t), -pNum(j, k, b, t), dNum(h, c, 7 - dx - dy)]


# (dx, dy) ranges of the two rectangle families (Lean: `plainDegs`, `sharedDegs`)
PLAIN = [(dx, dy) for dx, dy in product(range(1, 4), repeat=2) if 6 - dx - dy >= 2]
SHARED = [(dx, dy) for dx, dy in product(range(1, 4), repeat=2) if 7 - dx - dy >= 2]


def lex_clause(g, a, k, bs, d):
    """`archiveMinTwoLexClause g a (a+1) k bs d`: equal frequencies force the
    incidence rows of a and a+1 (towards the partner group) into lex order."""
    b = a + 1
    return ([-dNum(g, a, d)] + ([dNum(g, b, d + 1)] if d < 6 else [])
            + [(1 if ((bs >> (k - 1 - i)) & 1) == 0 else -1) * adj(g, u, i) for u in (a, b) for i in range(k)]
            + [-adj(g, a, k), adj(g, b, k)])


# ordered group pairs (g, h), h not g and not partner(g) (Lean: `extraGroupPairs`)
EXTRA = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]


def extra_row(k, a, t, d):
    """`extraRow (extraGroupPairs[k]) a t d`: adjacency pattern t of (g,a) towards h
    forces freq(g,a) >= d iff d <= popcount(t)."""
    g, h = EXTRA[k]
    pat = [(t >> (5 - j)) & 1 for j in range(6)]
    return ([(-1 if z else 1) * pNum(g, h, a, j) for j, z in enumerate(pat)]
            + [(1 if d <= sum(pat) else -1) * dNum(g, a, d)])


def parse_pins(spec):
    out = []
    for tok in filter(None, (spec or "").split(",")):
        neg = tok.startswith("-")
        g, a, d = map(int, tok.lstrip("-").split("."))
        out.append([(-1 if neg else 1) * dNum(g, a, d)])
    return out


def recipes(pins):
    R = []
    def block(name, rows, *params):
        R.extend((name, params, j, rows[j]) for j in range(len(rows)))
    for i in range(1296): R.append(("saturation", (i,), 0, candidate(i)))
    for p in range(216): block("support", support(p), p)
    for r in range(17): block("projectionLo", ctrRow(17, 19, 9073, lambda u: 1297 + u, False, r), r)
    for r in range(19): block("projectionHi", ctrRow(19, 17, 9396, lambda u: 1297 + u, True, r), r)
    for g in range(4):
        idx = lambda u, g=g: dNum(g, (u // 5) % 6, 2 + u % 5)
        for r in range(11): block("excessLo", ctrRow(11, 19, excessBase(g), idx, False, r), g, r)
        for r in range(19): block("excessHi", ctrRow(19, 11, excessBase(g) + 209, idx, True, r), g, r)
    R.append(("anchor", (), 0, [wordNum((0, 0, 0, 0))]))
    for g, a in product(range(4), range(6)):
        for bits in range(64): block("degreeRow", degree_rows(g, a, bits), g, a, bits)
        R.append(("degreeUnit", (g, a), 0, [dNum(g, a, 0)]))
    for cpi, a, b in product(range(6), range(6), range(6)):
        i, j = CP[cpi]
        R.append(("leavesUsed", (cpi, a, b), 0, [pNum(i, j, a, b), dNum(i, a, 2), dNum(j, b, 2)]))
    for g, a, d in product(range(4), range(1, 5), range(2, 7)):
        R.append(("freeOrder", (g, a, d), 0, [-dNum(g, a, d), dNum(g, a + 1, d)]))
    for g, d in product(range(1, 3), range(2, 7)):
        R.append(("partnerOrder", (g, d), 0, [-dNum(g, 0, d), dNum(g + 1, 0, d)]))
    for g, a in product(range(1, 4), range(1, 6)):
        R.append(("leafPartner", (g, a), 0, [dNum(g, a, 2)]))
    for g, a in product(range(1, 4), range(1, 6)):
        R.append(("groupZeroUnique", (g, a), 0, [dNum(g, 0, 2), dNum(0, a, 2)]))
    for cpi, o, a, b, c in product(range(6), range(2), range(6), range(6), range(6)):
        for n, (dx, dy) in enumerate(PLAIN):
            R.append(("rectPlain", (cpi, o, a, b, c, n), 0, rect_plain(cpi, o, a, b, c, dx, dy)))
        for n, (dx, dy) in enumerate(SHARED):
            for t in range(6):
                R.append(("rectShared", (cpi, o, a, b, c, n, t), 0,
                          rect_shared(cpi, o, a, b, c, dx, dy, t)))
    for g, a in product(range(4), range(1, 5)):
        for k in range(6):
            for bs in range(2 ** k):
                for d in range(1, 7):
                    R.append(("lex", (g, a, k, bs, d), 0, lex_clause(g, a, k, bs, d)))
    for k, a, t, d in product(range(8), range(6), range(64), range(1, 7)):
        R.append(("extraDegree", (k, a, t, d), 0, extra_row(k, a, t, d)))
    block("pins", pins)
    return R


def write_dimacs(path, rows):
    nv = max(abs(x) for r in rows for x in r)
    with open(path, "w", newline="\n") as fh:
        fh.write(f"p cnf {nv} {len(rows)}\n")
        for r in rows:
            fh.write(" ".join(map(str, r)) + " 0\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out")
    ap.add_argument("--pins", default="")
    ap.add_argument("--recipes")
    a = ap.parse_args()
    R = recipes(parse_pins(a.pins))
    write_dimacs(a.out, [r[3] for r in R])
    if a.recipes:
        with open(a.recipes, "w", newline="\n") as fh:
            json.dump([[r[0], list(r[1]), r[2]] for r in R], fh)
    print(a.out, len(R))


if __name__ == "__main__":
    main()
