"""Audit the small repeat and incidence counts for the initial budget-44 cuts."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

R = [tuple(q for q in range(256) if q.bit_count() == k) for k in range(9)]
U = 3
star = {q for q in R[4] if U & q == U}
core = (U, *(q for q in R[3] if U & q == U))
outside = [q for q in R[3] if U & q != U]
shadow = {q: {f for f in R[4] if f & q == q and f not in star} for q in outside}
assert (len(star), len(core)) == (15, 7)
assert min(map(len, shadow.values())) == 4
assert min(len(x | y) for x, y in combinations(shadow.values(), 2)) == 7
assert min(len(x | y | z) for x, y, z in combinations(shadow.values(), 3)) == 9
assert min(sum(q & t == q for t in outside) for q in R[2] if q != U) == 5

repeat_peaks = set()
for blocked in star:
    missing5 = {f for f in R[5] if blocked & f == blocked}
    assert len(missing5) == 4
    assert {q for q in R[4] if all(f in missing5 for f in R[5] if q & f == q)} == {blocked}
    assert all(sum(q & f == q for f in missing5) <= 1 for q in R[4] if q not in star)
    present5 = set(R[5]) - missing5
    allowed = [group for k in range(len(core) + 1) for group in combinations(core, k)
               if all(not any((q | t) & f == q | t for f in present5)
                      for q, t in combinations(group, 2))]
    repeat_peaks.add(max(sum(2 if q == U else 1 for q in group) for group in allowed))
assert repeat_peaks == {2}
print("All 15 blocked-four patterns have total core repeat weight at most two.")

margins = set()
for g, b, off_star in product(range(9), range(5), range(3)):
    if g + b > 8 or g < (0, 4, 7)[off_star] or (b == 4 and g != 4):
        continue
    slope = 8 - 4 - 2 * off_star
    assert slope >= 0
    margin = 8 - 2 - 2 * b + 4 * slope
    assert margin > 0
    margins.add(margin)
assert min(margins) == 4
assert 16 + 14 + (3 * 5 - 3) + 3 == 45
assert 8 * 5 - 2 * 12 - 4 * 2 == 8
assert 8 * 5 - 2 * 4 - 2 * 11 - 4 * 2 == 2
print("Pair-star margin at least 4. Three missing sixes need at least 45 holes.")
print("For exactly two missing sixes, zero or one outside four-hole gives a positive score.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
