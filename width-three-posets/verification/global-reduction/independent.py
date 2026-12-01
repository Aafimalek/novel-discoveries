#!/usr/bin/env python3
"""Independent replay of CertifiedGoodPair (GlobalReduction.lean) on given posets.

Shares no code with posets.py / hypotheses.py.  For each poset (list of strict
downset bitmasks) it

  * checks that the relation is a strict partial order, that the width is at
    most three (brute force over all 4-subsets) and that it is not a chain;
  * enumerates EVERY linear extension explicitly to get t and c(x, y);
  * for every ordered pair (a, b) evaluates the Lean definitions literally:
      ¬ b ≤ a, ¬ a < b, ∀ z < a, z < b, 3 c(a,b) ≤ 2 t, and for every finite set
      D ⊆ branch with BranchIdeal a b D, b ∈ D, D proper: CutCertificate a b D,
    where SingleCertificate / WeightedCertificate are transcribed from
    CutPropagation.lean (weights p, q decided exactly: the two inequalities are
    homogeneous linear in (p, q), so integer weights with p + q > 0 exist iff
    some rational lam = p/(p+q) in [0, 1] works; every critical lam is tried);
  * lists the balanced pairs.

Usage: python independent.py FILE.json [--dual]
FILE.json holds a list of downset-mask lists.
"""
import itertools
import json
import sys
from fractions import Fraction


def decode(down):
    n = len(down)
    lt = [[bool((down[j] >> i) & 1) for j in range(n)] for i in range(n)]  # lt[i][j]: i < j
    return n, lt


def check_order(n, lt):
    for i in range(n):
        assert not lt[i][i]
        for j in range(n):
            if lt[i][j]:
                assert not lt[j][i]
                for k in range(n):
                    if lt[j][k]:
                        assert lt[i][k]
    le = lambda i, j: i == j or lt[i][j]
    comp = lambda i, j: le(i, j) or le(j, i)
    assert not any(all(not comp(x, y) for x, y in itertools.combinations(s, 2))
                   for s in itertools.combinations(range(n), 4)), "width > 3"
    assert any(not comp(x, y) for x, y in itertools.combinations(range(n), 2)), "chain"
    return le


def extensions(n, lt):
    out = []

    def rec(prefix, used):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        for v in range(n):
            if not used[v] and all(used[u] for u in range(n) if lt[u][v]):
                used[v] = True
                prefix.append(v)
                rec(prefix, used)
                prefix.pop()
                used[v] = False

    rec([], [False] * n)
    return out


def counts(n, exts):
    c = [[0] * n for _ in range(n)]
    for e in exts:
        pos = {v: i for i, v in enumerate(e)}
        for x in range(n):
            for y in range(n):
                if pos[x] < pos[y]:
                    c[x][y] += 1
    return len(exts), c


def certified(n, lt, le, a, b):
    """Literal CutCertificate check at every proper BranchIdeal containing b."""
    branch = [z for z in range(n) if le(b, z) and not lt[a][z]]
    inb = set(branch)
    lower = {u: frozenset(z for z in branch if le(z, u)) for u in branch}
    upper = {x: len([z for z in branch if not lt[x][z]]) for x in branch}

    def earlier(x, y):
        return len([z for z in branch if not lt[x][z] and not le(y, z)])

    failing = []
    for r in range(1, len(branch)):
        for Dt in itertools.combinations(branch, r):
            D = set(Dt)
            if b not in D:
                continue
            if not all(w in D for z in D for w in branch if le(w, z)):
                continue  # not a BranchIdeal
            out = [z for z in branch if z not in D]
            ok = False
            for x in out:
                for u in D:
                    for v in D:
                        U = len(lower[u] | lower[v])
                        if upper[x] <= min(len(lower[u]), len(lower[v])) + U:
                            ok = True
            if not ok:
                for u in D:
                    for v in D:
                        U = len(lower[u] | lower[v])
                        al, be = U - len(lower[u]), U - len(lower[v])
                        if al + be == 0:
                            continue
                        for x in out:
                            for y in out:
                                if x == y:
                                    continue
                                c1 = (earlier(x, y), upper[y])   # p-coeff, q-coeff
                                c2 = (upper[x], earlier(y, x))
                                rhs = 2 * (al + be) * U - 2 * al * be  # per unit p+q
                                # inequality: (al+be)(lam*c[0] + (1-lam)*c[1]) <= rhs
                                crit = {Fraction(0), Fraction(1)}
                                for cc in (c1, c2):
                                    if cc[0] != cc[1]:
                                        lam = Fraction(rhs - (al + be) * cc[1],
                                                       (al + be) * (cc[0] - cc[1]))
                                        if 0 <= lam <= 1:
                                            crit.add(lam)
                                for lam in crit:
                                    if all((al + be) * (lam * cc[0] + (1 - lam) * cc[1]) <= rhs
                                           for cc in (c1, c2)):
                                        ok = True
            if not ok:
                failing.append(sorted(D))
    return branch, failing


def analyse(down):
    n, lt = decode(down)
    le = check_order(n, lt)
    exts = extensions(n, lt)
    t, c = counts(n, exts)
    rows = []
    any_cert = False
    for a in range(n):
        for b in range(n):
            if a == b or le(b, a) or lt[a][b]:
                continue
            if not all(lt[z][b] for z in range(n) if lt[z][a]):
                continue
            weak = 3 * c[a][b] <= 2 * t
            branch, failing = certified(n, lt, le, a, b)
            cert = weak and not failing
            any_cert |= cert
            rows.append({"a": a, "b": b, "Pr": str(Fraction(c[a][b], t)), "weak": weak,
                         "branch": branch, "uncertified_cuts": failing[:3],
                         "certified_pair": cert})
    balanced = [(x, y, str(Fraction(c[x][y], t))) for x in range(n) for y in range(x + 1, n)
                if not le(x, y) and not le(y, x) and t <= 3 * c[x][y] <= 2 * t]
    return {"down": list(down), "t": t, "some_certified_pair": any_cert,
            "good_pairs": rows, "balanced_pairs": balanced}


def dual(down):
    n = len(down)
    return [sum(1 << j for j in range(n) if (down[j] >> i) & 1) for i in range(n)]


def main():
    posets = json.load(open(sys.argv[1]))
    for P in posets:
        if "--dual" in sys.argv:
            P = dual(P)
        r = analyse(P)
        print(json.dumps(r), flush=True)
    print(json.dumps({"summary": {"posets": len(posets)}}))


if __name__ == "__main__":
    main()
