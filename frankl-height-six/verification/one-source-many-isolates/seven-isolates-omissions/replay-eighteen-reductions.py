"""Check the finite counts used in the written seven-isolate budget-18 reduction."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path


I = frozenset(range(7))
RANKS = [{frozenset(s) for s in combinations(sorted(I), k)} for k in range(8)]
T0 = frozenset(range(3))
J = I - T0


def contains_in_rank(trace, rank):
    return {x for x in RANKS[rank] if trace <= x}


def triple_region(triple):
    return {x for x in RANKS[3] if len(x & triple) >= 2}


def overlaps():
    largest_four_overlap = max(len({x for x in RANKS[4] if x <= v & w})
                               for v, w in combinations(RANKS[5], 2))
    largest_triple_overlap = max(len({x for x in RANKS[3] if x <= v & w})
                                 for v, w in combinations(RANKS[5], 2))
    assert (largest_four_overlap, largest_triple_overlap) == (1, 4)
    assert 3 * 4 - 3 * largest_four_overlap + 2 * 6 - largest_triple_overlap + 3 == 20
    for t, u in combinations(RANKS[3], 2):
        fours = contains_in_rank(t, 4) | contains_in_rank(u, 4)
        overlap = triple_region(t) & triple_region(u)
        if len(t & u) < 2:
            assert len(fours) + 18 - len(overlap) >= 22
            continue
        assert len(fours) == len(overlap) == 7
        pair = t & u
        required_sets = []
        for x in I - t - u:
            assert pair | {x} in overlap
            for deep in (t, u):
                side = {y for y in RANKS[3] if y <= deep | {x}} - {deep, pair | {x}}
                assert len(side) == 2 and not side & overlap
                required_sets.append(side)
        assert len(required_sets) == 6 and len(set.union(*required_sets)) == 12
        assert len(overlap) + len(required_sets) > 18 - len(fours)
    print("All 595 pairs of deep triples are excluded at budget 18.")


def extensions():
    required_fours = contains_in_rank(T0, 4)
    region = triple_region(T0)
    sides = region - {T0}
    allowed_fours = {x for x in RANKS[4] if len(x & J) >= 3}
    assert len(allowed_fours) == 13
    triples_in = {x: {t for t in RANKS[3] if t <= x} for x in RANKS[4]}
    assert all(not (triples_in[x] & region) for x in allowed_fours)
    assert all(len(triples_in[x] & triples_in[y]) <= 1
               for x, y in combinations(allowed_fours, 2))
    assert all(len(contains_in_rank(p, 3) - sides) >= 3
               for p in RANKS[2] if not p <= T0)
    assert all(len(contains_in_rank(p, 3) - region) >= 3
               for p in RANKS[2] if not p <= T0)
    for v in RANKS[5]:
        fours = {x for x in RANKS[4] if x <= v}
        assert len(fours & required_fours) == (2 if T0 <= v else 0)
        if not T0 <= v:
            assert all(len(triples_in[x] & region) <= 2 for x in fours)
        else:
            k = v - T0
            assert len(k) == 2
            assert all(len(x & T0) == len(x & k) == 2 for x in fours - required_fours)
        for x, y in combinations(fours - required_fours, 2):
            if T0 <= v:
                assert len((triples_in[x] & triples_in[y]) - region) == 1
    for x in RANKS[1]:
        centre = contains_in_rank(x, 3)
        assert len(centre) == 15
        for v in RANKS[5]:
            assert 15 + 11 - sum(t <= v for t in centre) >= 20
        for other in RANKS[1] - {x}:
            assert len(centre | contains_in_rank(other, 3)) == 25
        for pair in RANKS[2]:
            if not x <= pair:
                assert len(contains_in_rank(pair, 3) - centre) == 4
    print("Checked missing fives, star overlaps, outside-pair extensions and the 13 permitted fours.")


def scores():
    min_slope = Q(4)
    for d in range(19):
        for r in range(4):
            if 5 * r > d:
                continue
            t = d - 5 * r
            if d >= 17:
                t = min(t, (21 + 6) // 3)
            slope = 4 - Q(t, 4) - r
            min_slope = min(min_slope, slope)
    assert min_slope == 0
    assert 32 - 20 - 10 == 2
    assert 32 - 3 - Q(54, 5) - 6 - 3 == Q(46, 5)
    assert (67 - 3 - 1 - 1 - 3, 4 - 2 - 3 * Q(1, 4)) == (59, Q(5, 4))
    assert (32 - 6 - Q(3 * 15, 5) - 3, 4 - Q(15, 4)) == (14, Q(1, 4))
    assert 4 - Q(14, 4) == Q(1, 2)
    assert (82 + 9 - 52, 11 - 9) == (39, 2)
    costs = [(8, 0), (8, Q(9, 4)), (20, 3), (3, Q(9, 8)),
             (12, Q(3, 2)), (2, 0), (9, Q(9, 4))]
    constant, slope = map(sum, zip(*costs))
    assert (82 + 9 - constant, 11 - slope) == (29, Q(7, 8))
    print("All claimed score margins have strictly positive constant and nonnegative slope.")


if __name__ == "__main__":
    source = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    print(f"{sha256(source).hexdigest()}  {Path(__file__).name} (LF)")
    overlaps()
    extensions()
    scores()
