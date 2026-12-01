#!/usr/bin/env python3
"""Exact local classifications and arithmetic for the complete seventeen-budget proof."""
from fractions import Fraction as Q
from itertools import combinations, product


def rank(k):
    return tuple(sum(1 << x for x in s) for s in combinations(range(7), k))


def subset(a, b):
    return a & b == a


ranks = tuple(rank(k) for k in range(8))
T0, J, I = 7, 120, 127
deep = {T0 | 1 << j for j in range(3, 7)}
t_pairs = [x for x in ranks[2] if subset(x, T0)]
j_pairs = [x for x in ranks[2] if subset(x, J)]
j_triples = [x for x in ranks[3] if subset(x, J)]


def score(t):
    return 4 * (t & T0).bit_count() + 2 * (t & J).bit_count() - 9


def check_overlaps():
    for t, u in combinations(ranks[3], 2):
        shadow = [{x for x in ranks[4] if subset(v, x)} for v in (t, u)]
        region = [{x for x in ranks[3] if (v & x).bit_count() >= 2} for v in (t, u)]
        cover = len(shadow[0] | shadow[1])
        shared = len(region[0] & region[1])
        assert cover + 18 - shared >= 18
    for a, b in combinations(ranks[5], 2):
        overlap4 = sum(subset(x, a & b) for x in ranks[4])
        overlap3 = sum(subset(x, a & b) for x in ranks[3])
        assert 8 + 12 - overlap4 - overlap3 >= 15
    for x in ranks[1]:
        star = {t for t in ranks[3] if subset(x, t)}
        for hole in ranks[5]:
            assert 15 + 11 - sum(subset(t, hole) for t in star) >= 20
    print("Two deep triples require at least 18 omissions; a star and missing five require at least 20")
    print("Two missing fives force at least 15 triple/four holes")


def check_deep():
    permitted_fours = {f for f in ranks[4] if (f & J).bit_count() >= 3}
    assert len(permitted_fours) == 13 and J in permitted_fours
    novel_regions = [{t for t in ranks[3] if subset(t, f)} for f in permitted_fours]
    mandatory_triple_region = {t for t in ranks[3] if (t & T0).bit_count() >= 2}
    assert all(len(region) == 4 and not (region & mandatory_triple_region)
               for region in novel_regions)
    assert all(score(t) <= 3 for t in ranks[3] + ranks[4] if t != T0 and t not in deep)
    assert all(sum(subset(x, v) for x in deep) == (2 if subset(T0, v) else 0)
               for v in ranks[5])
    permitted = {x for x in range(128) if subset(x, T0) or (x & J).bit_count() >= 3}
    assert all(score(x) >= 3 for x in permitted if x == T0 or x.bit_count() >= 5)
    patterns, candidates = 0, 0
    for side_choices in product(t_pairs, repeat=4):
        base = {T0} | deep | {
            p | 1 << j for j, selected in zip(range(3, 7), side_choices, strict=True)
            for p in t_pairs if p != selected
        }
        assert len(base) == 13 and sum(map(score, base)) == 31
        patterns += 1
        for k in j_pairs:
            five = T0 | k
            for p, q in combinations(t_pairs, 2):
                fours = (p | k, q | k)
                mixed = p & q | k
                missing = base | set(fours) | {five, mixed}
                if any(sum(subset(t, f) for t in missing if t.bit_count() == 3) < 3
                       for f in fours):
                    continue
                assert len(missing) == 17 and sum(map(score, missing)) == 43
                assert not (set(j_triples) & missing)
                present = {x for row in ranks[3:] for x in row if x not in missing}
                assert all(a | b in present for a, b in combinations(present, 2))
                permitted_more = {x for x in range(128) if x & J == k}
                assert sum(x in missing for x in permitted_more if x.bit_count() == 3) == 1
                assert all(score(x) >= 3 for x in permitted_more if x.bit_count() >= 4)
                candidates += 1
    assert (patterns, candidates) == (81, 162)
    print("All 13 extra four types requiring four fresh omissions identified as C1/C2")
    print("Checked 81 mandatory deep patterns and 162 labelled missing-five equalities")


def check_arithmetic():
    for d in range(18):
        for r in range(4):
            if 5 * r > d:
                continue
            cap = min(7, d - 5 * r) if d == 17 else d - 5 * r
            assert 4 - Q(cap, 4) - r >= 0
    # Constant and L coefficient in the documented estimates.
    assert 32 - 19 - 10 == 3
    assert Q(32 - 2 - 6 - 3) - Q(3 * 17, 5) == Q(54, 5)
    assert 67 - 2 - 1 - 1 - 2 == 61 and 4 - 2 - 2 * Q(1, 4) == Q(3, 2)
    assert Q(32 - 5 - 2 - 3) - Q(3 * 14, 5) == Q(68, 5)
    assert 4 - Q(14, 4) == Q(1, 2) and 4 - Q(13, 4) == Q(3, 4)
    no_five = (8 + 3 * 3 + 20 + 3 + 12, 4 * Q(9, 8) + 3 + 12 * Q(1, 8))
    one_five = (8 + 2 * 3 + 2 + 20 + 3 + 12 + 2 + 9, 4 * Q(9, 8) + 12 * Q(1, 8))
    assert no_five == (52, 9) and one_five == (62, 6)
    assert (85 + 9 - no_five[0], 11 - no_five[1]) == (42, 2)
    assert (85 + 9 - one_five[0], 11 - one_five[1]) == (32, 5)
    print("All short-slice and star margins positive. Tall-deep margins 42 + 2L and 32 + 5L.")


if __name__ == "__main__":
    check_overlaps()
    check_deep()
    check_arithmetic()
