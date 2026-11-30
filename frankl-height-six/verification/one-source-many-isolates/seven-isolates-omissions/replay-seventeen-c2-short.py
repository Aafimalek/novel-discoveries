#!/usr/bin/env python3
"""Check the C2 short-slice trace facts and rational margins."""
from fractions import Fraction as Q
from itertools import combinations, product


def masks(labels, size):
    return [sum(1 << i for i in row) for row in combinations(labels, size)]


def subset(a, b):
    return a & b == a


T0, J, EXTRA = 7, 120, 57
ranks = [masks(range(7), k) for k in range(8)]
t_pairs = masks(range(3), 2)
j_triples = set(masks(range(3, 7), 3))
extra_triples = {x for x in ranks[3] if subset(x, EXTRA)}


def score(trace):
    return 10 * (trace & T0).bit_count() + 6 * (trace & J).bit_count() - 24


def main():
    count, max_charge = 0, 0
    for sides in product(t_pairs, repeat=4):
        for r_pres in extra_triples:
            side_holes = {p | (1 << j) for j, chosen in zip(range(3, 7), sides, strict=True)
                          for p in t_pairs if p != chosen}
            missing = ({T0, EXTRA} | {T0 | 1 << j for j in range(3, 7)} |
                       side_holes | (extra_triples - {r_pres}))
            assert tuple(sum(x.bit_count() == k for x in missing) for k in (3, 4)) == (12, 5)
            assert len(j_triples & missing) <= 1 and J not in missing
            present = [x for row in reversed(ranks[3:]) for x in row if x not in missing]
            present_set = set(present)
            assert all(a | b in present_set for a, b in combinations(present, 2))
            above = {}
            for a in present:
                above[a] = 1 + max((h for b, h in above.items() if subset(a, b)), default=0)
            h = [max(n for b, n in above.items() if subset(a, b)) for a in range(128)]
            assert h[T0] == h[EXTRA] == 3
            assert all(h[x] >= 4 for x in ranks[3] if x != T0)
            exceptional = {x for x in ranks[2] if h[x] == 4}
            assert exceptional <= set(t_pairs) and len(exceptional) <= 2
            assert all(h[x] == 5 for xs in ranks[:3] for x in xs if x not in exceptional)
            allowed = {x for x in range(128) if subset(x, T0) or (x & J).bit_count() >= 3}
            assert all(h[x | T0] >= 3 for x in range(128) if x not in allowed)
            assert {x for x in allowed if x.bit_count() == 4 and h[x] < 4} == {EXTRA}
            max_charge = max(max_charge, sum(score(x) for x in missing))
            count += 1
    assert (count, max_charge) == (324, 68)
    assert (2 * Q(25, 6) + 6 + Q(3, 2) + 12 * Q(1, 6)) == Q(107, 6)
    assert 128 * 3 - max_charge + 24 - 128 == 212
    assert 30 - Q(107, 6) == Q(73, 6)
    print("324 C2 patterns, exact chains and omission charges, maximum charge 68")
    print("Short-deep margin 89/5 + L and tall-deep/short-R margin 212 + 73L/6")


if __name__ == "__main__":
    main()
