"""Check the two finite counts in the budget-43 (t,a)=(2,14) exclusion."""
from itertools import combinations, product


def shadow(rank, count):
    subsets = sorted(combinations(range(7), rank), key=lambda s: sum(1 << i for i in s))
    return len({t for s in subsets[:count] for t in combinations(s, rank - 1)})


lower = [(r, shadow(4, 14 - r) + shadow(3, r)) for r in range(1, 9)]
assert min(bound for _, bound in lower) == 23
print("Support >=7 shadow lower bounds", lower)

for f in (5, 6):
    for a1, a2, b2 in product(range(5), range(5), range(6)):
        b1 = 10 - f - b2
        if b1 < 0 or a1 + a2 + 2 * f > 14:
            continue
        if b1 > a1 or 2 * b2 > 4 * a2:
            continue
        if b2 and a2 < 2:
            continue
        if 3 * b1 + 4 * b2 > 4 * (a1 + a2):
            continue
        if 3 * b1 + 4 * b2 > 4 * a1 + min(b2, 4) * a2:
            continue
        raise AssertionError((f, a1, a2, b1, b2))
print("No count tuple for a=14, b=10, and a missing six.")
