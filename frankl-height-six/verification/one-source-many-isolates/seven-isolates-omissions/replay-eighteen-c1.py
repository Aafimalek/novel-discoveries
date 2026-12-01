"""Check the final C1 trace restrictions and rational margins for budget 18."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

I = frozenset(range(7))
T0 = frozenset(range(3))
J = I - T0
RANKS = [{frozenset(points) for points in combinations(sorted(I), k)} for k in range(8)]


def check_traces():
    groups = {q: {q | {t} for t in T0} for q in RANKS[3] if q <= J}
    all_mixed = {m for group in groups.values() for m in group}
    assert len(groups) == 4 and len(all_mixed) == 12
    ascents = 0
    for q, group in groups.items():
        assert len(group) == 3
        for mixed in group:
            # A member in the four adds a trace point to any member in Q.
            assert q < mixed and q | mixed == mixed
            chain = [mixed, *[mixed | set(sorted(I - mixed)[:i]) for i in range(1, 4)]]
            assert all(left < right for left, right in zip(chain, chain[1:]))
            assert [len(x) for x in chain] == [4, 5, 6, 7]
            ascents += 1
    allowed = {x for rank in RANKS for x in rank if x <= T0 or len(x & J) >= 3}
    high_weights = [2 * (len(x & T0) + F(len(x & J), 2)) - 5 for x in allowed if len(x) >= 5]
    assert min(high_weights) == 1
    assert max(2 * (len(x & T0) + F(len(x & J), 2)) - 4
               for rank in RANKS[3:5] for x in rank) == 3
    shallow = {x for x in allowed if (x <= J or len(x & T0) >= 2)}
    assert {x for x in shallow if len(x) <= 4} == (
        {frozenset(), T0, J} | {p for p in RANKS[2] if p <= T0} | groups.keys())
    short_margins = []
    for repeats in range(5):
        slope = F(3, 2) + repeats * F(9, 8) + (4 - repeats) * F(3, 8)
        constant = 8 + 6 + 2 + 3 * repeats + 6 * (4 - repeats)
        assert slope <= 6 and constant <= 40
        short_margins.append((6 - slope, 74 + 4 - constant))
    assert all(slope >= 0 and constant >= 38 for slope, constant in short_margins)
    print(f"Checked {ascents} repeated-triple mixed-four obstructions and all five repeat counts.")


@lru_cache(maxsize=None)
def ml(a, b, leaves):
    return max(a * size + b * F(size * (leaves - k) + k, leaves)
               for k in range(leaves + 1) for size in range(1, k + 2))


def g(a, b):
    point = max(F(0), min(F(1), (a + b) / (2 * b)))
    return point * (a + b * (1 - point))


def phi(n):
    if n < 7:
        head = [0, 1, 2, 3, 4, 2, 3][n] * F((n + 4) ** 2, 8)
    else:
        head = max(F((n + 4) ** 2, 8), 6 * (n + 2))
    tail = 8 * n + F(8 * n * n, n - 1) if n >= 4 else 0
    return max(0, 2 - n) + 2 * (n + 2) + head + tail


def both_tall_arithmetic():
    beta = F(5)
    endpoints = F(7, 3), F(17, 3)
    scores = [2 * (a * len(x & T0) + 3 * len(x & J)) - (3 * a + 12) + beta
              for a, rank in product(endpoints, RANKS[3:5]) for x in rank
              if x != T0 and not T0 <= x]
    assert max(scores) == F(32, 3) < 11
    finite = []
    for leaves in range(5, 12):
        for common in range(leaves + 1):
            for outside in (0, 1):
                delta = leaves - common - outside
                if delta < 0:
                    continue
                push = 2 if common == 0 else 4 if common == 1 else common + 2
                coupling = F(5, leaves) * (2 * phi(common) + (1 - outside) * delta * push)
                for direction in (-1, 1):
                    a = F(12, 3) + direction * F(5 * delta, 3 * leaves)
                    pair_a, j_a = 7 - a, 3 * a - 11
                    pair_cost = 2 * max(10, 17 - a, max(0, ml(pair_a, 10, leaves)) - pair_a) + 10
                    j_cost = 4 * max(0, ml(j_a, 10, leaves)) + max(0, 3 * a - 1)
                    p_score = 609 - 11 * a - 11
                    top = (3 * a + 17) * (leaves + 1) - 10
                    finite.append(p_score + top - 10 - pair_cost - j_cost - coupling)
    assert min(finite) > 0
    tails = []
    for a in endpoints:
        pair_a, j_a = 7 - a, 3 * a - 11
        top = 3 * a + 17
        coefficient = top - 2 * g(pair_a, beta * 2) - 3 * g(j_a, beta * 2) - beta / 3
        constant = (609 - 11 * a + top - 6 * beta
                    - 2 * (2 * abs(pair_a) + 4 * beta + abs(17 - a))
                    - 3 * (abs(j_a) + 2 * beta) - abs(3 * a - 1) - 50 * beta)
        tails.append((coefficient, constant))
    assert min(coefficient for coefficient, _ in tails) == F(302, 45)
    assert min(constant for _, constant in tails) == F(506, 3) > 168
    assert F(302, 45) - F(32, 5) == F(14, 45)
    assert 168 - 11 - 16 == 141
    assert 141 + 12 * F(14, 45) - F(1620, 12) == F(146, 15) > 0
    print(f"Both-tall adjusted margin: min {min(finite)} for L=5..11, "
          "and at least 146/15 starting at L=12.")


if __name__ == "__main__":
    clean = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    print(f"{sha256(clean).hexdigest()}  {Path(__file__).name} (LF)")
    check_traces()
    both_tall_arithmetic()
