#!/usr/bin/env python3
"""Generate the canonical-semantics CNF for a maximal order-6 design of a given size.

Every variable has a fixed meaning in terms of a design D (see VARIABLES below), so
every clause family is a true statement about any linear, saturated design of the
given size that satisfies the stated normalization.  The Lean link proves one
soundness lemma per family and recognizes each row by its variable numbers.

Variables (DIMACS numbering, Lean index = DIMACS - 1):
  W(u)       1    + 216*u0 + 36*u1 + 6*u2 + u3          word u is in D
  P(p,a,b)   1297 + 36*p + 6*a + b                       pair (i_p,a),(j_p,b) is used
  T(g,a,d)   1513 + 36*g + 6*a + (d-1),  d = 1..6         freq (g,a) >= d
  S(g,k,j)   1657 + g*STRIDE + (k-1)*(K+1) + (j-1)        among the first k inputs of the
                                                           group-g counter at least j are true
with coordinate pairs p = 0..5 : (0,1),(0,2),(0,3),(1,2),(1,3),(2,3).
"""

import argparse
from itertools import combinations, product

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PIDX = {ij: p for p, ij in enumerate(PAIRS)}
N6 = range(6)


def W(u):
    return 1 + 216 * u[0] + 36 * u[1] + 6 * u[2] + u[3]


def P(i, j, a, b):
    if i > j:
        i, j, a, b = j, i, b, a
    return 1297 + 36 * PIDX[i, j] + 6 * a + b


def T(g, a, d):
    assert 1 <= d <= 6
    return 1513 + 36 * g + 6 * a + (d - 1)


def partner(g):
    return 1 if g == 0 else 0


def build(size, m, sort=True, rect=False, anchor_sort=True, cand=False, max_common=2, pins=(), coord_sort=False, match=False, t5=False, isolated=False, anchor_sym=False, min_highs=False, all_thr=False):
    rows = []
    families = []

    def add(fam, clause):
        rows.append(clause)
        families.append(fam)

    words = list(product(N6, repeat=4))
    # 1. word -> pair
    for u in words:
        for (i, j) in PAIRS:
            add("wordPair", [-W(u), P(i, j, u[i], u[j])])
    # 2. pair -> some supporting word
    for (i, j) in PAIRS:
        for a, b in product(N6, repeat=2):
            sup = [W(u) for u in words if u[i] == a and u[j] == b]
            add("support", [-P(i, j, a, b)] + sup)
    # 3. linearity: two distinct words sharing a pair are not both chosen
    for (i, j) in PAIRS:
        for a, b in product(N6, repeat=2):
            sup = [u for u in words if u[i] == a and u[j] == b]
            for u, v in combinations(sup, 2):
                # emit once: only for the first coordinate pair on which u, v agree
                agree = [(k, l) for (k, l) in PAIRS if u[k] == v[k] and u[l] == v[l]]
                if agree[0] == (i, j):
                    add("collision", [-W(u), -W(v)])
    # 4. saturation
    for u in words:
        add("candidate", [P(i, j, u[i], u[j]) for (i, j) in PAIRS])
    # 5. degree thresholds by truth table over the partner group
    for g, a in product(range(4), N6):
        h = partner(g)
        nb = [P(g, h, a, b) for b in N6]
        for pattern in product((0, 1), repeat=6):
            block = [-v if bit else v for bit, v in zip(pattern, nb)]
            c = sum(pattern)
            for d in range(1, 7):
                add("threshold", block + [T(g, a, d) if d <= c else -T(g, a, d)])
    # 5b. the same truth tables over every other coordinate (frequency = number of
    # neighbours in any other coordinate, by linearity)
    if all_thr:
        for g, a in product(range(4), N6):
            for h in range(4):
                if h == g or h == partner(g):
                    continue
                nb = [P(g, h, a, b) for b in N6]
                for pattern in product((0, 1), repeat=6):
                    block = [-v if bit else v for bit, v in zip(pattern, nb)]
                    c = sum(pattern)
                    for d in range(1, 7):
                        add("thresholdAll", block + [T(g, a, d) if d <= c else -T(g, a, d)])
    # 6. minimum frequency m and the anchor (0,0) of frequency exactly m
    for g, a in product(range(4), N6):
        for d in range(1, m + 1):
            add("minimum", [T(g, a, d)])
    add("anchor", [-T(0, 0, m + 1)])
    for k in range(m):
        add("anchorWord", [W((0, k, k, k))])
    for lit in pins:
        add("pin", [lit])
    # 7. per-group counter: sum_a sum_{d=1..6} T(g,a,d) = size, i.e. sum_a freq(g,a) = |D|.
    # S(g,k,j) (k = 1..36, j = 1..18): at least j of the first k inputs are true,
    # input t = 6a + (d-1) being T(g,a,d).
    K = size
    n_in = 36
    base = 1657

    def S(g, k, j):
        assert 1 <= k <= 36 and 1 <= j <= 18
        return base + 648 * g + 18 * (k - 1) + (j - 1)

    for g in range(4):
        xs = [T(g, a, d) for a in N6 for d in range(1, 7)]
        for k in range(1, n_in + 1):
            x = xs[k - 1]
            for j in range(1, K + 2):
                s = S(g, k, j)
                if k == 1:
                    if j == 1:
                        add("count", [-x, s])
                        add("count", [-s, x])
                    else:
                        add("count", [-s])
                    continue
                prev = S(g, k - 1, j)
                add("count", [-prev, s])
                if j == 1:
                    add("count", [-x, s])
                else:
                    add("count", [-S(g, k - 1, j - 1), -x, s])
                add("count", [-s, prev, x])
                if j >= 2:
                    add("count", [-s, prev, S(g, k - 1, j - 1)])
        add("countTotal", [S(g, n_in, K)])
        add("countTotal", [-S(g, n_in, K + 1)])
    nvars = base + 4 * 648 - 1
    # 8. rectangle cuts
    if rect:
        for (i, j) in PAIRS:
            for a, b in product(N6, repeat=2):
                for da, db in product(range(m, 7), repeat=2):
                    r = 6 - da - db
                    if r > 0 and r * r + (6 - r) * m > size:
                        cl = [P(i, j, a, b)]
                        if da < 6:
                            cl.append(T(i, a, da + 1))
                        if db < 6:
                            cl.append(T(j, b, db + 1))
                        add("rectangle", cl)
    # 8b. candidate degree clauses.  For an unused pair x=(i,a), y=(j,b) with
    # freq x <= da, freq y <= db, and a set C of common neighbours in group l,
    # every z in group k unused with both x and y has freq z >= 6-da-db+|C|.
    if cand:
        for (i, j) in PAIRS:
            k, l = [g for g in range(4) if g not in (i, j)]
            for a, b in product(N6, repeat=2):
                for da, db in product(range(m, 7), repeat=2):
                    r = 6 - da - db
                    pre = [P(i, j, a, b)]
                    if da < 6:
                        pre.append(T(i, a, da + 1))
                    if db < 6:
                        pre.append(T(j, b, db + 1))
                    for kk, ll in ((k, l), (l, k)):
                        for ncom in range(0, max_common + 1):
                            need = r + ncom
                            if need <= m or need > 6:
                                continue
                            for C in combinations(N6, ncom):
                                commons = []
                                for c in C:
                                    commons += [-P(i, ll, a, c), -P(j, ll, b, c)]
                                for z in N6:
                                    add("candDeg", pre + commons + [P(i, kk, a, z), P(j, kk, b, z), T(kk, z, need)])
    # 9. degree sorting of free labels
    if sort:
        for g in range(4):
            start = 1 if g == 0 else m
            for a in range(start, 5):
                for d in range(m + 1, 7):
                    add("sort", [-T(g, a, d), T(g, a + 1, d)])
        if match and m == 1:
            # refined matching bound (anchor (0,0) of frequency one with word (0,0,0,0)):
            # 2N >= freq(i,0) + freq(j,0) + 25 for coordinates 1 <= i < j <= 3
            for i, j in ((1, 2), (1, 3), (2, 3)):
                for a in range(1, 7):
                    for b in range(1, 7):
                        if a + b > 2 * size - 25 and (a == 1 or a + b - 1 <= 2 * size - 25)                                 and (b == 1 or a + b - 1 <= 2 * size - 25):
                            add("matching", [-T(i, 0, a), -T(j, 0, b)])
        if t5 and m == 1 and 1 <= size - 14 <= 6:
            # perfect unused matching between the nonzero labels of i, j forces every nonzero
            # label of k to frequency >= 3, so f(k,0) <= size - 15
            from itertools import permutations
            for k in (1, 2, 3):
                i, j = [g for g in (1, 2, 3) if g != k]
                for pi in permutations(range(1, 6)):
                    add("t5", [-T(k, 0, size - 14)] + [P(i, j, a, pi[a - 1]) for a in range(1, 6)])
        if isolated and m == 1:
            # EXPERIMENT ONLY (no Lean proof): no word with four frequency-one labels
            for u in product(N6, repeat=4):
                add("isolated", [-W(u)] + [T(g, u[g], 2) for g in range(4)])
        if min_highs and m == 2:
            # group 0 has the least number of labels of frequency >= 3: if it has >= p
            # (i.e. f(0,6-p) >= 3, labels 1..5 sorted, f(0,0) = 2) then every (7-p)-set of
            # labels of another coordinate contains one of frequency >= 3
            for g in (1, 2, 3):
                for p in range(1, 5):
                    for S in combinations(N6, 7 - p):
                        add("minHighs", [-T(0, 6 - p, 3)] + [T(g, a, 3) for a in S])
        if anchor_sym and m == 2:
            # symmetry of the two anchor words under coordinate permutations of 1..3 and the
            # joint swap of labels 0,1 there: f(1,0) is minimal among f(g,a), g in 1..3,
            # a in 0..1, and f(2,0) <= f(3,0)
            for g in (1, 2, 3):
                for a in (0, 1):
                    if (g, a) != (1, 0):
                        for d in range(m + 1, 7):
                            add("anchorSym", [-T(1, 0, d), T(g, a, d)])
            for d in range(m + 1, 7):
                add("anchorSym", [-T(2, 0, d), T(3, 0, d)])
        if coord_sort:
            # coordinates 1..3 sorted by the frequency of their anchor label 0
            for g in (1, 2):
                for d in range(m + 1, 7):
                    add("coordSort", [-T(g, 0, d), T(g + 1, 0, d)])
        if anchor_sort:
            for a in range(0, m - 1):
                for d in range(m + 1, 7):
                    add("anchorSort", [-T(1, a, d), T(1, a + 1, d)])
    rows = [r for r in rows]
    return nvars, rows, families


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("size", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("out")
    ap.add_argument("--no-sort", action="store_true")
    ap.add_argument("--rect", action="store_true")
    ap.add_argument("--no-anchor-sort", action="store_true")
    ap.add_argument("--cand", action="store_true")
    ap.add_argument("--coord-sort", action="store_true")
    ap.add_argument("--match", action="store_true")
    ap.add_argument("--t5", action="store_true")
    ap.add_argument("--anchor-sym", action="store_true")
    ap.add_argument("--min-highs", action="store_true")
    ap.add_argument("--all-thr", action="store_true")
    ap.add_argument("--isolated", action="store_true")
    ap.add_argument("--max-common", type=int, default=2)
    args = ap.parse_args()
    nv, rows, fams = build(args.size, args.m, not args.no_sort, args.rect,
                           not args.no_anchor_sort, args.cand, args.max_common, coord_sort=args.coord_sort, match=args.match, t5=args.t5, isolated=args.isolated, anchor_sym=args.anchor_sym, min_highs=args.min_highs, all_thr=args.all_thr)
    with open(args.out, "w", newline="\n") as f:
        f.write(f"p cnf {nv} {len(rows)}\n")
        for r in rows:
            f.write(" ".join(map(str, r)) + " 0\n")
    from collections import Counter
    print(args.out, nv, len(rows), dict(Counter(fams)))


if __name__ == "__main__":
    main()
