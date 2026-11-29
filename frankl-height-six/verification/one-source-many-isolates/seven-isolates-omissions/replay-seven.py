#!/usr/bin/env python3
"""Independently check the finite score constants and repeat packings."""
from itertools import combinations
from math import comb


def masks(rank):
    return [sum(1 << i for i in xs) for xs in combinations(range(7), rank)]


def packings(size, allowed):
    triples = masks(3)
    unions = []
    compatible = []
    for i, a in enumerate(triples):
        compatible.append(
            sum(1 << j for j in range(i + 1, len(triples))
                if (a | triples[j]).bit_count() != 4 or (a | triples[j]) == allowed)
        )
        unions.append([a | b for b in triples])

    def visit(chosen, candidates):
        if len(chosen) == size:
            ranks = {unions[i][j] for i, j in combinations(chosen, 2)}
            yield sum(u.bit_count() == 5 for u in ranks)
            return
        while candidates.bit_count() >= size - len(chosen):
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            yield from visit((*chosen, i), candidates & compatible[i])

    values = list(visit((), (1 << len(triples)) - 1))
    return len(values), min(values)


def main():
    triples = masks(3)
    fours = masks(4)
    assert len(triples) == 35
    assert all(sum(a & b == 0 for b in triples) == 4 for a in triples)
    assert all(sum(t & a == a for t in triples) == 5 for a in masks(2))
    assert all(sum(t & a == a and t & b == b for t in triples) <= 1
               for a, b in combinations(masks(2), 2))
    assert all(sum(t & q == t for t in triples) == 4 for q in fours)
    circle = [sum(1 << ((i + k) % 7) for k in range(3)) for i in range(7)]
    assert max(len(a) for k in range(8) for a in combinations(circle, k)
               if all(x & y for x, y in combinations(a, 2))) == 3

    for s in range(36):
        r = max(int(16 <= s <= 19), (4 * s - 70 + 9) // 10)
        assert s - 5 * r <= 15, (s, r)
    print("Seven-point cyclic and disjointness score bound passed")

    n6, r6 = packings(6, 0b1111)
    n7, r7 = packings(7, 0)
    assert n6 > 0 and r6 >= 2
    assert n7 > 0 and r7 >= comb(7, 2) - 3
    print(f"Six repeat triples, possible adjacency in one four: {n6} packings, minimum {r6} five-unions")
    print(f"Seven repeat triples, no adjacency: {n7} packings, minimum {r7} five-unions")

    # All slopes in L are nonnegative, so checking the minimum L suffices.
    L = 5
    checks = [7 * (L + 1) - 4 * L - 2 - 15,
              7 * (L + 1) - 5 * L - 1 - 15,
              7 * (L + 1) - 5 * L - 2 - 15 + 1,
              7 * (L + 1) - 6 * L - 1 - 15 + 3 * r6,
              7 * (L + 1) - 7 * L - 15 + 3 * r7,
              7 * (L + 1) - 5 * L - 1 - 15]
    assert min(checks) > 0
    print("Integer score margins at L=5:", checks)


if __name__ == "__main__":
    main()
