#!/usr/bin/env python3
"""Exact data behind Counterexample10.lean.

For down = [0,0,2,2,10,14,11,27,91,255] (ten elements):
  * t and every c(a, b) by two independent methods (ideal DP of hypotheses.py
    and explicit enumeration of all linear extensions in independent.py);
  * the set of good pairs with no fork directly above b, which must equal the
    Lean list `nofork`, and for each of them 2 t < 3 c(a, b) (the hypothesis
    `high` of no_certifiedGoodPair);
  * the weak good pairs (3 c <= 2 t), each with a fork directly above b;
  * the balanced pairs (so the poset satisfies the 1/3-2/3 property).
"""
from fractions import Fraction

from hypotheses import extension_counts
import independent as ind

DOWN = (0, 0, 2, 2, 10, 14, 11, 27, 91, 255)
NOFORK = [(0, 2), (0, 4), (0, 5), (1, 0), (2, 6), (2, 7), (2, 8), (3, 2), (4, 5), (4, 6),
          (6, 7), (7, 8), (8, 9)]

n = len(DOWN)
t, N = extension_counts(DOWN)
m, lt = ind.decode(DOWN)
le = ind.check_order(m, lt)
t2, c = ind.counts(m, ind.extensions(m, lt))
assert t == t2 and all(N[x][y] == c[x][y] for x in range(n) for y in range(n) if x != y)
print(f"t = {t} (both methods); all c(a,b) agree")

nofork, weak = [], []
for a in range(n):
    for b in range(n):
        if a == b or le(b, a) or lt[a][b] or not all(lt[z][b] for z in range(n) if lt[z][a]):
            continue
        S = [z for z in range(n) if le(b, z) and not lt[a][z] and z != b]
        mins = [z for z in S if not any(lt[w][z] for w in S)]
        if len(mins) < 2:
            nofork.append((a, b))
        if 3 * c[a][b] <= 2 * t:
            weak.append((a, b, len(mins)))
assert nofork == NOFORK, nofork
for a, b in nofork:
    assert 2 * t < 3 * c[a][b]
    print(f"nofork ({a},{b}): c = {c[a][b]}, Pr = {Fraction(c[a][b], t)}, 2t = {2*t} < 3c = {3*c[a][b]}")
for a, b, k in weak:
    assert k == 2
    print(f"weak ({a},{b}): Pr = {Fraction(c[a][b], t)}, fork directly above b")
bal = [(x, y, Fraction(c[x][y], t)) for x in range(n) for y in range(x + 1, n)
       if not le(x, y) and not le(y, x) and t <= 3 * c[x][y] <= 2 * t]
print("balanced pairs:", [(x, y, str(p)) for x, y, p in bal])
print("OK: the hypothesis `high` of no_certifiedGoodPair holds for all 13 pairs")
