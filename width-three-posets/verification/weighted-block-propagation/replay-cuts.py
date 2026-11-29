#!/usr/bin/env python3
"""Exact replay of the whole-branch example against the hypotheses of the
Lean theorem `exists_balanced_of_cut_certificates`.

The poset is the exclusive branch of `weighted-low-anchors/whole-branch.py`:
the chain b<p, ordinally below two rails x0<...<x10 and y0<...<y10, with the
extra relations x0<y2, x1<y3, y2<x2 and transitive closure. In the width-three
realization an isolated label `a` is adjoined, so `Branch a b` is the whole
listed poset.

Every order ideal D of the branch with b in D and D != branch is enumerated.
For each, a `CutCertificate` is searched for using exactly the static integer
inequalities of `SingleCertificate` and `WeightedCertificate` in
CutPropagation.lean. The script also checks the two-maxima domination
hypothesis. Integer arithmetic only.
"""
from itertools import product
import json


def build():
    prefix = ["b", "p"]
    X = [f"x{k}" for k in range(11)]
    Y = [f"y{k}" for k in range(11)]
    labels = prefix + X + Y
    less = {(u, v) for rail in (prefix, X, Y) for i, u in enumerate(rail) for v in rail[i + 1:]}
    less |= {(u, v) for u in prefix for v in X + Y}
    less |= {("x0", "y2"), ("x1", "y3"), ("y2", "x2")}
    changed = True
    while changed:
        new = {(u, w) for (u, v) in less for (v2, w) in less if v == v2} - less
        changed = bool(new)
        less |= new
    assert all((v, v) not in less for v in labels)
    assert not any((u, v) in less and (v, u) in less for u in labels for v in labels)
    return labels, less


def ideals(labels, less, root):
    """All order ideals containing root, by closure under adding minimal elements."""
    preds = {v: {u for u in labels if (u, v) in less} for v in labels}
    start = frozenset({root} | preds[root])
    seen, stack = {start}, [start]
    while stack:
        D = stack.pop()
        for v in labels:
            if v not in D and preds[v] <= D:
                E = D | {v}
                if E not in seen:
                    seen.add(E)
                    stack.append(E)
    return seen, preds


def main():
    labels, less = build()
    S = labels
    lt = lambda u, v: (u, v) in less
    le = lambda u, v: u == v or lt(u, v)
    upper = {x: sum(1 for z in S if not lt(x, z)) for x in S}            # |pooledUpper x|
    lower = {u: frozenset(z for z in S if le(z, u)) for u in S}          # pooledLower u
    gate = {(x, y): sum(1 for z in S if not lt(x, z) and not le(y, z))  # |earlierGate x y|
            for x in S for y in S}

    # Domination by the two maximal labels.
    m1, m2 = "x10", "y10"
    assert all(le(z, m1) or le(z, m2) for z in S)

    def single(x, u, v):
        size = len(lower[u] | lower[v])
        return upper[x] <= min(len(lower[u]), len(lower[v])) + size

    def weighted(x, y, u, v, p, q):
        size = len(lower[u] | lower[v])
        al, be = size - len(lower[u]), size - len(lower[v])
        if p + q == 0 or al + be == 0 or x == y:
            return False
        rhs = 2 * (p + q) * ((al + be) * size)
        extra = 2 * (p + q) * (al * be)
        return ((al + be) * (p * gate[x, y] + q * upper[y]) + extra <= rhs and
                (al + be) * (p * upper[x] + q * gate[y, x]) + extra <= rhs)

    # At the separating cut (heads x2, y3; H=2, i=2, j=3) the static gate sets
    # reproduce the written head bounds C=8, C+A=16, C+B=17 with A=8, B=9.
    assert (gate["x2", "y3"], gate["y3", "x2"], upper["x2"], upper["y3"]) == (8, 8, 16, 17)

    all_ideals, preds = ideals(labels, less, "b")
    full = frozenset(S)
    proper = [D for D in all_ideals if D != full]
    stats = {"single": 0, "weighted": 0}
    tight = []
    failures = []
    witnesses = []
    for D in sorted(proper, key=lambda D: (len(D), sorted(D))):
        heads = [v for v in S if v not in D and preds[v] <= D]
        anchors = sorted(D)
        found = None
        for x in heads:
            for u, v in product(anchors, repeat=2):
                if single(x, u, v):
                    found = ("single", x, u, v)
                    break
            if found:
                break
        if not found:
            for x, y in product(heads, repeat=2):
                if x == y:
                    continue
                A = upper[x] - gate[x, y]
                B = upper[y] - gate[y, x]
                for u, v in product(anchors, repeat=2):
                    if weighted(x, y, u, v, B, A):
                        found = ("weighted", x, y, u, v, B, A)
                        break
                if found:
                    break
        if found:
            stats[found[0]] += 1
            witnesses.append([sorted(D), list(found)])
        else:
            failures.append(sorted(D))
    print(json.dumps({
        "branch_size": len(S),
        "proper_ideals_containing_b": len(proper),
        "single_certificates": stats["single"],
        "weighted_certificates": stats["weighted"],
        "failures": failures,
        "two_maxima_dominate": True,
        "weighted_cuts": [w for w in witnesses if w[1][0] == "weighted"],
    }, sort_keys=True))
    return witnesses, failures


if __name__ == "__main__":
    main()
