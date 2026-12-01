"""Audit the new finite shape counts in the budget-45 four-extension cuts."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path

R = [tuple(q for q in range(256) if q.bit_count() == i) for i in range(9)]
U = 3
star = {q for q in R[4] if q & U == U}
outside = [t for t in R[3] if t & U != U]
shadow = {t: {q for q in R[4] if t & q == t and q not in star} for t in outside}

tight = [ts for ts in combinations(outside, 3)
         if len(set().union(*(shadow[t] for t in ts))) <= 9]
assert len(tight) == 120
assert all(all((t | u).bit_count() == 4 for t, u in combinations(ts, 2)) for ts in tight)
assert 4 * 4 - 6 == 10
print("120 tight off-star triple profiles; every pair union has rank four.")

count = 0
for u in R[1]:
    if u & U != u:
        continue
    for D in R[4]:
        if D & U:
            continue
        off_fives = {u | D}
        through = {U | (D ^ (1 << i)) for i in range(8) if D >> i & 1}
        fives = off_fives | through
        assert len(fives) == 5 and len(through) == 4
        assert all(any(q & f == q and f not in fives for f in R[5]) for q in R[4])
        count += 1
assert count == 30
assert 15 + 30 + 5 > 45
assert (8 * 5 - 4 * 4 - 2 - 2 * 4 - 10,
        8 * 5 - 4 * 4 - 2 - 4 * 4 - 4,
        8 * 5 - 4 * 4 - 2 - 2 * 4 - 4) == (4, 2, 10)
print("30 possible five-hole star profiles retain a five above every four.")

A = 15
r4 = {q for q in R[4] if (q & A).bit_count() == 3}
outside = [t for t in R[3] if t & A != t]
more = {t: {q for q in R[4] if t & q == t and q not in r4} for t in outside}
assert min(map(len, more.values())) == 3
near = [ts for ts in combinations(outside, 2) if len(more[ts[0]] | more[ts[1]]) <= 5]
assert near and all((t | u).bit_count() == 4 and (t | u) != A for t, u in near)
assert 3 * 3 - 3 == 6
assert [6 * 4 - 18, 4 * 4 - 12, 4 * 4 - 10] == [6, 4, 6]
print(f"{len(near)} tight two-triple profiles over a blocked present four; all unions differ from it.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
