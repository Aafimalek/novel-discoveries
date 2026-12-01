"""Independently check the trace and score counts for the seven-isolate C2 lift."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path


def mask(points):
    return sum(1 << point for point in points)


def subset(a, b):
    return a & b == a


FULL, T0, J = 127, 7, 120
R = mask((0, 3, 4, 5))
Q0, J0 = R & J, 1 << 6
RANKS = [{mask(s) for s in combinations(range(7), rank)} for rank in range(8)]


def subsets(trace, rank):
    return {sub for sub in RANKS[rank] if subset(sub, trace)}


def score(trace, weights, beta):
    return 2 * sum(w for i, w in enumerate(weights) if trace >> i & 1) - sum(weights) + beta


def check_tall_traces():
    def allowed(trace):
        return all(subset(trace, tall) or (trace | tall).bit_count() >= 6 for tall in (T0, R))

    low = {trace for rank in RANKS[:5] for trace in rank if allowed(trace)}
    mixed_fours = {mask((6, i, q, q1)) for i in (1, 2)
                   for q, q1 in combinations((3, 4, 5), 2)}
    assert low == {0, 1, 6, T0, Q0, R} | mixed_fours
    weights = (Q(1), Q(3, 2), Q(3, 2), Q(1), Q(1), Q(1), Q(0))
    assert sorted(score(x, weights, 1) for x in mixed_fours) == [1] * 6
    assert [score(x, weights, 1) for x in (0, 1, 6, Q0, T0, R, FULL)] == [-6, -4, 0, 0, 2, 2, 8]
    assert all(score(x, weights, 1) >= 3
               for rank in RANKS[5:] for x in rank if allowed(x))
    assert max(score(x, weights, 1) for rank in RANKS[:3] for x in rank) == 0
    assert max(score(x, weights, 1) for rank in RANKS[3:5] for x in rank) == 4
    return mixed_fours


def check_skeleton_extensions(mixed_fours):
    deep_fours = {T0 | (1 << j) for j in range(3, 7)}
    permitted_fours = {x for x in RANKS[4] if (x & J).bit_count() >= 3}
    side_triples = {sub | (1 << j) for sub in subsets(T0, 2) for j in range(3, 7)}
    r_triples = subsets(R, 3)
    mix_triples = {x for x in RANKS[3] if (x & T0).bit_count() == 1}
    int_pairs = subsets(T0, 2)
    fours_over = {x: {f for f in RANKS[4] if subset(x, f)}
                  for rank in RANKS[:4] for x in rank}
    shorts = (5, 5, 5, 3, 3, 3, 3)
    assert all(score(x, shorts, 3) >= 6
               for rank in RANKS[5:] for x in rank if (x & J).bit_count() >= 3)
    assert score(T0, shorts, 3) == 6
    count = 0
    for keep in product(range(3), repeat=4):
        absent_sides = {T0 ^ (1 << i) | (1 << j) for j, k in enumerate(keep, 3)
                        for i in range(3) if i != k}
        assert absent_sides <= side_triples and len(absent_sides) == 8
        for keep_r in r_triples:
            base = {T0, R} | deep_fours | absent_sides | (r_triples - {keep_r})
            assert len(base) == 17
            extras = ((RANKS[3] | RANKS[4]) - base) - permitted_fours
            for extra in extras | {0}:
                holes = base | ({extra} if extra else set())
                assert not ((permitted_fours - {R}) & holes)
                assert not (mixed_fours & holes)
                assert len(subsets(J, 3) & holes) <= 2
                assert sum(not any(subset(p, t) for t in RANKS[3] - holes)
                           for p in int_pairs) <= 2
                assert all(fours_over[t] - holes for t in RANKS[3] - {T0})
                assert all(any(x & t == x for t in mix_triples - holes)
                           for x in {0, *subsets(T0, 1)})
                assert all(fours_over[p] - holes for p in int_pairs)
                assert not extra or score(extra, shorts, 3) <= 8
                count += 1
    print(f"Checked {count} labeled relaxations of the C2 skeleton and its possible extra hole.")


def check_margins():
    # Cost (constant, coefficient of L), allowing the empty slice.
    tall_items = [(2, 0)] * 2 + [(2, Q(1, 2))] * 2 + [(1, Q(1, 8))] * 6
    const, slope = map(sum, zip(*tall_items))
    assert (128 - 18 * 4 + 6 - const, 8 - slope) == (48, Q(25, 4))
    short_items = [(24, 0), (26, Q(25, 3)), (24, 12), (24, 0),
                   (6, Q(3, 2)), (24, 2)]
    const, slope = map(sum, zip(*short_items))
    # At most two missing J-triples, and two height-one J-triples.
    assert (316 - 8 + 24 - const, 30 - slope) == (204, Q(37, 6))
    print("Both tall margin at least 48 + 25L/4; short R margin at least 204 + 37L/6.")


if __name__ == "__main__":
    clean = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    print(f"{sha256(clean).hexdigest()}  {Path(__file__).name} (LF)")
    check_skeleton_extensions(check_tall_traces())
    check_margins()
