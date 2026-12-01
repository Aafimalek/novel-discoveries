"""Audit the tight two-six case in the written eight-isolate budget-43 reduction."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from hashlib import sha256


def subsets(mask, rank):
    return {q for q in range(256) if q & mask == q and q.bit_count() == rank}


def star(left, right, ranks, w):
    return {q for rank in ranks for q in subsets(left, rank) | subsets(right, rank) if q & w}


def heights_by_successor(present):
    @cache
    def height(trace):
        return 1 + max((height(u) for u in present if trace != u and trace & u == trace), default=0)

    return {q: max((height(u) for u in present if q & u == q), default=0) for q in range(256)}


def heights_by_chains(present):
    tower = {q: 1 for q in present}
    for q in sorted(present, key=int.bit_count, reverse=True):
        for sub in present:
            if sub != q and sub & q == sub:
                tower[sub] = max(tower[sub], tower[q] + 1)
    answer = [0] * 256
    for q, length in tower.items():
        sub = q
        while True:
            answer[sub] = max(answer[sub], length)
            if not sub:
                break
            sub = (sub - 1) & q
    return dict(enumerate(answer))


def capacity(present, repeats):
    height = heights_by_successor(present)
    assert height == heights_by_chains(present)
    unrestricted = 0
    conditioned = Counter()
    for q in range(256):
        if q.bit_count() > 4:
            continue
        required = {q | r for r in repeats if q & r != q}
        if any(join.bit_count() > 5 or height[join] >= 4 for join in required):
            continue
        fives = {join for join in required if join.bit_count() == 5}
        cap = (0 if height[q] >= 6 else 1 if height[q] == 5 else 5 if height[q] == 4 else 16)
        if not fives:
            unrestricted += cap
        elif len(fives) == 1:
            conditioned[next(iter(fives))] += cap
    # Five full-trace members and at most one member of rank five.
    return 6 + unrestricted + max(conditioned.values(), default=0)


def main():
    print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
    # Relabel the shared five to labels 0..4, the common star point to 0,
    # and the two outer points to 5 and 6. The remaining point is 7.
    left, right, z, w = 63, 95, 128, 1
    threes, fours, fives = (star(left, right, (rank,), w) for rank in (3, 4, 5))
    assert (len(threes), len(fours), len(fives)) == (14, 16, 9)
    assert 3 + 3 * 5 - 3 + 15 + 14 == 44
    base_present = {q for q in range(256) if q.bit_count() >= 4} - fours - fives - {left, right}
    results = Counter()
    for repeats in combinations(sorted(threes), 2):
        present = base_present - {q | z for q in repeats}
        assert all(q | z in base_present for q in repeats)
        assert all(any(q & f == q for f in present if f & z and f.bit_count() == 5) for q in repeats)
        results[capacity(present, repeats)] += 1
    print(f"checked {sum(results.values())} possible pairs of missing repeated triples")
    print(f"source trace lower bound {219 - 43}, avoiding capacity at most {max(results)}")
    print(f"capacity histogram {sorted(results.items())}")
    assert sum(results.values()) == 91 and max(results) < 219 - 43


if __name__ == "__main__":
    main()
