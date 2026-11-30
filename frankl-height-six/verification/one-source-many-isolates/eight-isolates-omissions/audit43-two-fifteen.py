"""Audit the colex and external incidence counts for budget-43 group (2,15)."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path


def shadow(rank, count):
    colex = sorted(combinations(range(7), rank), key=lambda s: sum(1 << i for i in s))
    return len({q for s in colex[:count] for q in combinations(s, rank - 1)})


def split_shadow(fours):
    return [shadow(4, fours - r) + shadow(3, r) for r in range(1, 4 * fours // 7 + 1)]


assert shadow(4, 15) == 20 and min(split_shadow(14)) == 23
split = split_shadow(15)
assert split[0] == 23 and min(split[1:]) >= 25
print(f"Fourteen-four and fifteen-four shadow splits: {split_shadow(14)}; {split}")

surviving = []
for b, f, a1, a2, b2 in product(range(10, 12), (5, 6), range(6), range(6), range(7)):
    b1 = b - f - b2
    if not 0 <= b1 <= a1 or a1 + a2 + 2 * f > 15 or b2 > a1:
        continue
    if (b2 and a2 < 2) or 2 * b2 > 4 * a2 or (a2 <= 2 and 2 * b2 > a1):
        continue
    if 3 * b1 + 4 * b2 > 4 * a1 + min(b2, 4) * a2:
        continue
    surviving.append((b, f, a1, a2, b1, b2))
assert surviving == [(10, 5, 5, 0, 5, 0)]
print(f"Only external incidence profile: {surviving[0]}.")

six = set(range(6))
for triple in combinations(six, 3):
    t = set(triple)
    extension_triples = [
        {frozenset(q) for q in combinations(t | {x}, 3)} - {frozenset(t)}
        for x in six - t
    ]
    assert len(extension_triples) == 3
    assert len(set().union(*extension_triples)) == 9
    assert 1 + 2 * len(extension_triples) > 5
print("Every triple would require seven single-external four holes in the equality case.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
