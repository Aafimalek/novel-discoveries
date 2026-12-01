"""Exact replay for seventeen-c2.md: configuration C2 at budget 17, both tall slices.

Isolates 0..6: T0 = {0,1,2} with t = 0; Q = {3,4,5}; j0 = 6; R = {0,3,4,5}.
Weights w = (1, 3/2, 3/2, 1, 1, 1, 0), leaves 1/L each (beta = 1).
For every union-closed instance (side-triple choice x present triple of R) the
program bounds every slice by the height bound (H) and the tall-slice trace
restriction (S1) and checks the weighted sum is positive for 5 <= L <= LMAX,
then checks the linear tail bound for L > LMAX.
"""
import itertools, sys
from fractions import Fraction as Fr
pc = lambda x: bin(x).count('1')
bits = lambda s: sum(1 << i for i in s)
t, Qs, j0 = 0, [3, 4, 5], 6
T0 = bits([0, 1, 2]); Q = bits(Qs); R = bits([t] + Qs); FULL = 127

def instances():
    out = []
    for sc in itertools.product([0, 1, 2], repeat=4):       # T0-point dropped in the present side triple of each j
        for rp in [Q] + [(1 << t) | bits(p) for p in itertools.combinations(Qs, 2)]:
            M = {T0, R} | {T0 | (1 << j) for j in Qs + [j0]}
            for j, drop in zip(Qs + [j0], sc):
                for x in (0, 1, 2):
                    if x != drop: M.add((T0 & ~(1 << x)) | (1 << j))
            for rt in [Q] + [(1 << t) | bits(p) for p in itertools.combinations(Qs, 2)]:
                if rt != rp: M.add(rt)
            assert len(M) == 17
            pres = [x for x in range(128) if pc(x) >= 3 and x not in M]
            if all((x | y) not in M for x in pres for y in pres):
                out.append((sc, rp, frozenset(M)))
    return out

def heights(M):
    present = sorted([x for x in range(128) if pc(x) >= 3 and x not in M], key=pc, reverse=True)
    up = {}
    for x in present:
        up[x] = 1 + max([up[y] for y in present if y != x and (y & x) == x] or [0])
    h = {S: max([up[x] for x in present if (x & S) == S and x != S] or [0]) for S in range(128)}
    return h, up

def ML(A, B, L):
    return max(A * bb + B * (bb * (L - k) + k) / L for k in range(L + 1) for bb in (1, k + 1))
def g(A, B):
    k = (A + B) / (2 * B)
    return Fr(0) if k <= 0 else (A if k >= 1 else (A + B) ** 2 / (4 * B))

w = [Fr(1), Fr(3, 2), Fr(3, 2), Fr(1), Fr(1), Fr(1), Fr(0)]; beta = Fr(1)
Wt = sum(w)
cT = lambda T: 2 * sum(w[i] for i in range(7) if T >> i & 1) - Wt

def analyse(M):
    h, up = heights(M)
    hf = lambda S: up[S] if (pc(S) >= 3 and S not in M) else h[S]
    assert hf(T0) == 3 and hf(R) == 3
    allowed = lambda T: all((T & Ts) == T or hf(Ts | T) <= 2 for Ts in (T0, R))
    base = 128 * beta - sum(cT(T) + beta for T in M)
    items = []
    for T in range(127):
        if not allowed(T):
            if pc(T) < 3 and cT(T) + beta > 0:      # empty slice, but a missing low trace may cost
                items.append((T, [('c', 0), ('c', cT(T) + beta)]))
            continue
        opts = [(hf(T), 0)] if pc(T) >= 3 else [(h[T] + 1, 0), (h[T], -(cT(T) + beta))]
        alts = []
        for hh, gain in opts:
            H = 6 - hh
            if H <= 0: alts.append(('c', -gain))
            elif H == 1: alts.append(('c', max(0, beta - cT(T)) - gain))
            elif H == 2: alts.append(('m', -cT(T) - beta, -gain))
            else:
                assert cT(T) >= beta, ("tall slice with negative score", T)
                alts.append(('c', -gain))
        items.append((T, alts))
    return base, items

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200
inst = instances()
print(f"union-closed C2 instances: {len(inst)}")
ok = True; worst = None; tailw = None
for sc, rp, M in inst:
    base, items = analyse(M)
    for L in range(5, LMAX + 1):
        tot = base + (cT(FULL) + beta) * (L + 1) - 2 * beta
        for T, alts in items:
            tot -= max(a[1] if a[0] == 'c' else max(0, ML(a[1], 2 * beta, L)) + a[2] for a in alts)
        if worst is None or tot < worst[0]: worst = (tot, L, sc, rp)
        if tot <= 0: ok = False; print("FAIL", sc, rp, L, tot)
    coef = cT(FULL) + beta; const = base + cT(FULL) - beta
    for T, alts in items:
        coef -= max(g(a[1], 2 * beta) if a[0] == 'm' else Fr(0) for a in alts)
        const -= max(max((abs(a[1]) + 2 * beta + a[2]) if a[0] == 'm' else a[1] for a in alts), 0)
    if tailw is None or (coef, const) < tailw[:2]: tailw = (coef, const, sc, rp)
    if not (coef > 0 and coef * (LMAX + 1) + const > 0): ok = False; print("TAIL FAIL", sc, rp, coef, const)
print(f"exact range 5..{LMAX}: min weighted sum {worst[0]} (~{float(worst[0]):.3f}) at L={worst[1]}, sides={worst[2]}, R-triple={worst[3]}")
print(f"tail: weakest coefficient {tailw[0]} (~{float(tailw[0]):.4f}), constant {tailw[1]} (~{float(tailw[1]):.3f})")
print("C2 BUDGET-SEVENTEEN CHECK PASSED" if ok else "C2 BUDGET-SEVENTEEN CHECK FAILED")
sys.exit(0 if ok else 1)
