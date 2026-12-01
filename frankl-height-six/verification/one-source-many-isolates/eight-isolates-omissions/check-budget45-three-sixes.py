"""Audit the saturated two-six patterns needed by the budget-45 three-six cut."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path


def subsets(mask, k):
    return tuple(q for q in range(256) if q & mask == q and q.bit_count() == k)


def forced_fours(fives):
    joints = {f & g for f, g in combinations(fives, 2)}
    return {q for q in joints if q.bit_count() == 4}


u = 31
s1, s2 = u | 32, u | 64
w_union = s1 | s2
possible_third = set(subsets(255, 6)) - {s1, s2}
pools = set()
for first in combinations(subsets(s1, 5), 5):
    for second in combinations(subsets(s2, 5), 5):
        fours = forced_fours(first) | forced_fours(second)
        if len(fours) <= 16:
            assert len(fours) == 16
            pools.add(frozenset(fours))
assert len(pools) == 5

counts = Counter()
for fours in pools:
    w, = (1 << i for i in range(5) if all(q & (1 << i) for q in fours))
    assert fours == {q for s in (s1, s2) for q in subsets(s, 4) if q & w}
    for third in possible_third:
        internal = sum(q & third == q for q in fours)
        assert internal <= (5 if third & w_union != third else 7)
        counts[internal] += 1
assert sum(counts.values()) == 130
assert 16 + 14 + (3 * 5 - 3) + 3 == 45
assert 16 + 14 + (4 * 5 - 6) + 4 == 48
print("Five matched-star unions survive saturation. All 130 third-six tests have fewer than ten four holes.")
print(f"Histogram of internal fours in the third six: {sorted(counts.items())}.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
