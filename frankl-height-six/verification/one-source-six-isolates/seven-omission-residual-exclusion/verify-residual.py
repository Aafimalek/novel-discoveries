#!/usr/bin/env python3
"""Exact checks for the two profiles used by the written proof."""
from collections import Counter
from itertools import combinations
holes = {7, 11, 13, 14, 15, 19, 35}
pairs = [t for t in range(64) if t.bit_count() == 2]
H = (4, 8, 16)
for bits, want, allowed in (
    (29440, (1, 1, -7, -7, -15, -17), []),
    (31488, (2, 0, -6, -6, -14, -18), [2, 34]),
):
    P = ({t for t in range(64) if t.bit_count() >= 3} - holes) | {32}
    P |= {t for i,t in enumerate(pairs) if bits >> i & 1}
    assert all(a|b in P for a,b in combinations(P, 2))
    margin = tuple(len(P)-2*sum(bool(t & (1<<i)) for t in P) for i in range(6))
    assert margin == want
    def chain(ticks):
        assert all(t in P for t in ticks)
        assert all(a != b and a|b == b for a,b in zip(ticks, ticks[1:]))
    for a,u in zip(H, (47,47,55)):
        for b in (1,2):
            chain([a|32,a|32|b,a|35,u,63])
    chain([32,36,37,39,47,63])
    if bits == 31488:
        chain([34,38,39,47,63])
    h = {t:int(t in P) for t in range(64)}
    for t in reversed(range(64)):
        h[t] += max((h[t | 1<<k] for k in range(6) if not (t & 1<<k)),default=0)
    assert [t for t in range(64) if not t&28 and h[t]<6 and all(t|p in P for p in P)] == allowed
    if allowed:
        u = allowed[0] | allowed[1]
        assert h[u] >= 5
    assert h[0] <= 6
    print(bits, len(P), margin, allowed)
# After the aggregate inequality is expanded, constants use a1<=3,
# e3>=2, s2>=3, and s3>=L+1. The join bound is 2e1-6(L+2).
assert 3*2+2*3+4+28-2*3 == 38
assert 12-38 == -26
assert (6+1)-1 == 6 and (1+2+1+1) == 5
