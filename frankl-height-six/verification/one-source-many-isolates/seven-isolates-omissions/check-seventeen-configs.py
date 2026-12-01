#!/usr/bin/env python3
"""Check the two seventeen-omission configurations C1, C2 of
seventeen-obstruction.md: union closure of P on ranks >= 3, the omission count,
and the chain heights h(T) of the traces that may carry height-three slices.
Exact, no dependencies.  Usage: python check-seventeen-configs.py"""
from itertools import combinations

Q = 7
FULL = (1 << Q) - 1
rk = lambda m: bin(m).count("1")
msk = lambda *p: sum(1 << x for x in p)
T0, J = msk(0, 1, 2), msk(3, 4, 5, 6)


def base():
    miss = {T0} | {T0 | 1 << x for x in range(3, 7)}
    # sides (T0 \ {t}) + x for t in {0,1}: exceptional pairs {1,2} and {0,2}
    miss |= {(T0 & ~(1 << t)) | 1 << x for t in (0, 1) for x in range(3, 7)}
    return miss


def C1():
    return base() | {J} | {J & ~(1 << j) for j in (4, 5, 6)}


def C2():
    F = msk(0, 3, 4, 5)  # t = 0, a,b,c = 3,4,5, j0 = 6
    return base() | {F, msk(3, 4, 5), msk(0, 3, 4), msk(0, 3, 5)}


def h(P, T):
    """longest strict chain of P-traces all containing T (P includes ranks 6, 7)."""
    ups = sorted((S for S in P if S & T == T), key=rk)
    best = {}
    for S in ups:
        best[S] = 1 + max([best[R] for R in best if R & S == R and R != S] or [0])
    return max(best.values())


for name, miss, tall in (("C1", C1(), (T0, J)), ("C2", C2(), (T0, msk(0, 3, 4, 5)))):
    assert all(3 <= rk(m) <= 5 for m in miss)
    P = {m for m in range(1 << Q) if rk(m) >= 3 and m not in miss}
    closed = all((a | b) in P for a, b in combinations(P, 2))
    hs = [h(P, T) for T in tall]
    low = sorted(rk(T) for T in range(1 << Q) if rk(T) <= 4 and T not in P
                 and rk(T) >= 3 and h(P, T) <= 3)
    print(f"{name}: omissions {len(miss)}, P union-closed {closed}, "
          f"h of tall pair {hs}, ranks of missing rank-3/4 traces with h<=3: {low}")
    assert len(miss) == 17 and closed and hs == [3, 3]
print("SEVENTEEN CONFIGURATION CHECK PASSED")
