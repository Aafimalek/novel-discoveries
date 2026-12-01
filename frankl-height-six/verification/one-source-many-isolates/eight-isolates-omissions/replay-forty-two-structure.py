#!/usr/bin/env python3
"""Exact finite counts used in the written budget-42 reductions."""
from itertools import combinations


def subsets(elements, size):
    return {frozenset(x) for x in combinations(sorted(elements), size)}


points = frozenset(range(8))
ranks = [subsets(points, k) for k in range(9)]


def check_two_sixes():
    shared = frozenset(range(5))
    left, right = shared | {5}, shared | {6}
    for w in shared:
        lf = {f for f in subsets(left, 4) if w in f}
        lt = {t for t in subsets(left, 3) if w in t}
        for v in shared:
            nf, nt = (16, 14) if w == v else (17, 17)
            rf = {f for f in subsets(right, 4) if v in f}
            rt = {t for t in subsets(right, 3) if v in t}
            assert (len(lf), len(rf), len(lf | rf), len(lt | rt)) == (10, 10, nf, nt)
    z = 7
    containing = {t for layer in ranks[3:] for t in layer if z in t}
    for hole in [None, *(t for t in containing if len(t) <= 6)]:
        upper = {}
        for t in sorted(containing - {hole}, key=len, reverse=True):
            upper[t] = 1 + max((n for u, n in upper.items() if t <= u), default=0)
        below = {s: max((h for t, h in upper.items() if s <= t), default=0)
                 for layer in ranks[:4] for s in layer}
        assert all(below[s] >= 5 for layer in ranks[:3] for s in layer)
        deficient = {t for t in ranks[3] if below[t] < 5}
        allowed = {hole - {z}} if hole is not None and len(hole) == 4 else set()
        assert deficient <= allowed and all(below[t] >= 4 for t in deficient)
    print("Two-six overlap counts and every single outside-point rank 3-6 hole checked")


def check_four_and_star():
    four = frozenset(range(4))
    replacement = {f for f in ranks[4] if len(f & four) == 3}
    assert len(replacement) == 16
    assert max(sum(f <= six for f in replacement) for six in ranks[6]) == 8
    assert max(sum(t <= f for f in replacement) for t in ranks[3] if not t <= four) == 2
    assert {sum(t <= f for f in replacement) for t in ranks[3] if t <= four} == {4}

    pair = frozenset(range(2))
    star = {f for f in ranks[4] if pair <= f}
    assert len(star) == 15
    assert all(sum(q <= f for q in star) == (3 if pair <= f else 0) for f in ranks[5])
    assert all(sum(pair <= f and q <= f for f in ranks[5]) <= 1
               for q in ranks[4] - star)
    assert all(sum(t <= f for f in star) <= 1 for t in ranks[3] if not pair <= t)

    triple = frozenset(range(3))
    fives = {f for f in ranks[5] if triple <= f}
    ordinary = [{q for q in ranks[4] if q <= f and not triple <= q} for f in fives]
    assert len(fives) == 10 and all(len(s) == 3 for s in ordinary)
    assert len(set().union(*ordinary)) == 30
    assert len({q for q in ranks[4] if triple <= q}) == 5
    print("Replacement-four maximum 8, star overlap, and 25-hole exceptional shadow checked")


def check_margins():
    assert 2 + 10 + 19 + 10 + 6 > 42
    assert 15 + 17 + 9 + 2 > 42
    assert 14 + 16 + 9 + 2 == 41
    assert 10 + 25 + 15 > 42
    assert min(8 * (L + 1) - 32 for L in (4, 5)) == 8
    assert min(8 * (L + 1) - 26 - 2 * L for L in (4, 5)) == 6
    assert 8 * 5 - 2 * 4 - 4 - 12 == 16
    assert 8 * 5 - 4 * 4 - 2 - 2 * 4 - 6 == 8
    print("All exact score margins strictly positive at L=4 and increasing")


if __name__ == "__main__":
    check_two_sixes()
    check_four_and_star()
    check_margins()
