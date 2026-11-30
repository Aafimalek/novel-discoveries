#!/usr/bin/env python3
"""Exact trace and arithmetic check for the budget-seventeen C1 short-slice proof."""
from fractions import Fraction as Q
from itertools import combinations, product


def masks(points, size):
    return tuple(sum(1 << i for i in member) for member in combinations(points, size))


T0, J, I = 7, 120, 127
ranks = tuple(masks(range(7), k) for k in range(8))
j_triples = masks(range(3, 7), 3)
mixed_fours = {1 << t | q for t in range(3) for q in j_triples}
t0_pairs = masks(range(3), 2)


def subset(x, y):
    return x & y == x


def score_c(trace):
    return 10 * (trace & T0).bit_count() + 6 * (trace & J).bit_count() - 27


def check_patterns():
    patterns, most_exceptional = 0, 0
    for choices in product(t0_pairs, repeat=4):
        for present_j in j_triples:
            side_holes = {p | 1 << j for j, chosen in zip(range(3, 7), choices, strict=True)
                          for p in t0_pairs if p != chosen}
            omitted = {T0, J} | {T0 | 1 << j for j in range(3, 7)} | side_holes
            omitted |= set(j_triples) - {present_j}
            assert sum(x.bit_count() == 3 for x in omitted) == 12
            assert sum(x.bit_count() == 4 for x in omitted) == 5
            assert sum(score_c(x) + 3 for x in omitted) == 52
            present = [x for rank in reversed(ranks[3:]) for x in rank if x not in omitted]
            member = set(present)
            assert all(a | b in member for a, b in combinations(present, 2))
            upward = {}
            for a in present:
                upward[a] = 1 + max((n for b, n in upward.items() if subset(a, b)), default=0)
            above = {a: max(n for b, n in upward.items() if subset(a, b)) for a in range(128)}
            assert above[T0] == above[J] == 3
            assert above[present_j] == 5
            assert all(above[x] == 4 for x in (set(j_triples) - {present_j}) | mixed_fours)
            assert all(above[x] == 5 for x in ranks[3] if x in member)
            assert all(above[x] >= 4 for x in ranks[3] if x != T0)
            exceptional = {x for x in ranks[2] if not any(subset(x, y) for y in ranks[3] if y in member)}
            most_exceptional = max(most_exceptional, len(exceptional))
            assert len(exceptional) <= 2 and exceptional <= set(t0_pairs)
            assert all(above[x] == (4 if x in exceptional else 5)
                       for level in ranks[:3] for x in level)
            sides = [{y for y in side_holes if subset(x, y)} for x in exceptional]
            assert all(len(side) == 4 and all(above[y] >= 4 for y in side) for side in sides)
            assert sum(map(len, sides)) == len(set().union(*sides))
            allowed = {x for x in range(128)
                       if subset(x, T0) or (x & J).bit_count() >= 3}
            assert all(above[T0 | x] >= 3 for x in range(128) if x not in allowed)
            assert {x for x in allowed if x.bit_count() == 4} == mixed_fours | {J}
            assert all(score_c(x) >= 3 for x in allowed if x.bit_count() >= 5 or x == T0)
            assert all(score_c(x) + 3 <= 0 for level in ranks[:3] for x in level)
            patterns += 1
    assert (patterns, most_exceptional) == (324, 2)
    print("324 C1 patterns union-closed with the required heights, at most two exceptional pairs")
    print("Tall T0 allowed-rank and omission-cost checks passed")


def check_scores():
    def g(a):
        x = min(Q(1), max(Q(0), Q(a + 6, 12)))
        return x * (a + 6 - 6 * x)

    assert tuple(g(a) for a in (4, 6, 0, -4)) == (Q(25, 6), Q(6), Q(3, 2), Q(1, 6))
    assert (332, score_c(I) + 3, score_c(I) + 3 - 6) == (128 * 3 - 52, 30, 24)
    constants = 24 + 2 * 10 + 6 + 3 * 12 + 12 + 6 + 12 * 2
    slope = 2 * g(4) + 3 * g(6) + g(0) + 12 * g(-4)
    assert (constants, slope) == (128, Q(179, 6))
    assert (Q(32 - 5 - 2) - Q(3, 5) * 12, Q(4) - Q(12, 4)) == (Q(89, 5), Q(1))
    assert (332 + 24 - constants, 30 - slope) == (228, Q(1, 6))
    print("Exact short-T0 margin 89/5 + L and tall-T0/short-J margin 228 + L/6")


if __name__ == "__main__":
    check_patterns()
    check_scores()
