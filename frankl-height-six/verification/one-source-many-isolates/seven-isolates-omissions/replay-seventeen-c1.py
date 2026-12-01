"""Exact replay for seventeen-c1.md (budget 17, configuration C1, both slices tall).

Checks, with exact rational arithmetic:
 1. Gamma*(n, n-2) by exhaustive search (n <= 6) against the written bound Phi(n);
 2. the projection lemma Gamma_0 <= Gamma*(c, c-2) + p*psi(c) for p + c <= 6;
 3. the final weighted inequality for 5 <= L <= LMAX, every c, e and both
    endpoints of the admissible interval of rho = (q-p)/L (the margin is concave in rho);
 4. the analytic tail bound for L > LMAX.
"""
import itertools, sys
from fractions import Fraction as Fr

# ---------- 1-2. exhaustive tall-slice maxima ----------
def disjoint_families(points):
    pts = list(points); out = []
    def rec(i, blocks):
        if i == len(pts):
            out.append([frozenset(x) for x in blocks]); return
        x = pts[i]
        rec(i + 1, blocks)
        for blk in blocks:
            blk.append(x); rec(i + 1, blocks); blk.pop()
        blocks.append([x]); rec(i + 1, blocks); blocks.pop()
    rec(0, [])
    return out

def gamma_max(n_pi, n_c, theta):
    """max over intersection-closed K (empty set in K, no strict 4-chain) on
    Pi (n_pi points) + core (n_c points) with |K & Pi| <= 1 of sum (2|K|-theta)_+"""
    V = list(range(n_pi + n_c)); Pi = set(range(n_pi))
    ok = lambda K: len(K & Pi) <= 1
    cost = lambda K: max(0, 2 * len(K) - theta)
    best = 0
    for D in disjoint_families(V):
        if not all(ok(d) for d in D): continue
        cov = set().union(*D) if D else set()
        F = [v for v in V if v not in cov]
        base = sum(cost(d) for d in D)
        cands = []
        for r in range(1, len(D) + 1):
            for S in itertools.combinations(range(len(D)), r):
                U = frozenset().union(*[D[i] for i in S])
                for k in range(len(F) + 1):
                    for P in itertools.combinations(F, k):
                        if r == 1 and k == 0: continue
                        K = U | frozenset(P)
                        if ok(K) and cost(K) > 0: cands.append((K, cost(K)))
        allowed = set(D) | {frozenset()}
        m = len(cands)
        comp = [[(cands[i][0] & cands[j][0]) in allowed for j in range(m)] for i in range(m)]
        order = sorted(range(m), key=lambda i: -cands[i][1])
        bv = [0]
        def bb(idx, chosen, val, rem):
            if val + rem <= bv[0]: return
            if idx == m:
                bv[0] = max(bv[0], val); return
            i = order[idx]
            if all(comp[i][j] for j in chosen):
                chosen.append(i); bb(idx + 1, chosen, val + cands[i][1], rem - cands[i][1]); chosen.pop()
            bb(idx + 1, chosen, val, rem - cands[i][1])
        bb(0, [], 0, sum(c for _, c in cands))
        best = max(best, base + bv[0])
    return best + max(0, -theta)          # the empty complement (the slice maximum)

def Ns(n): return [0, 1, 2, 3, 4, 2, 3][n]
def Phi(n):
    small = max(Fr((n + 4) ** 2, 8), Fr(6 * (n + 2))) if n >= 7 else Ns(n) * Fr((n + 4) ** 2, 8)
    large = Fr(0) if n < 4 else Fr(8 * n) + Fr(8 * n * n, n - 1)
    return max(0, 2 - n) + 2 * (n + 2) + small + large
def psi(c): return Fr(2) if c == 0 else (Fr(4) if c == 1 else Fr(c + 2))

ok_all = True
G = {}
print("== tall-slice maxima Gamma*(n, n-2) (exhaustive) vs written bound Phi(n)")
for n in range(0, 7):
    G[n] = gamma_max(0, n, n - 2)
    good = G[n] <= Phi(n)
    ok_all &= good
    print(f"  n={n}: Gamma*={G[n]}  Phi={float(Phi(n)):.3f}  {'ok' if good else 'FAIL'}")
print("== projection lemma Gamma_0(p,c) <= Gamma*(c,c-2) + p*psi(c)  (theta = c, e = 0)")
for c in range(0, 6):
    for p in range(0, 7 - c):
        if p + c > 6: continue
        v = gamma_max(p, c, c); bd = G[c] + p * psi(c)
        good = v <= bd; ok_all &= good
        print(f"  p={p} c={c}: {v} <= {bd} {'ok' if good else 'FAIL'}")
    sys.stdout.flush()

# ---------- 3. final inequality ----------
b = Fr(3); beta = Fr(5)
_ml = {}
def ML(A, B, L):
    key = (A, B, L)
    if key not in _ml:
        best = None
        for k in range(L + 1):
            for bb_ in (1, k + 1):        # linear in the member count
                v = A * bb_ + B * (bb_ * (L - k) + k) / L
                if best is None or v > best: best = v
        _ml[key] = best
    return _ml[key]

def margin(L, c, e, a):
    W = 3 * a + 4 * b
    lows = [W - beta, a + 4 * b - beta, 3 * a + 2 * b - beta, 4 * b - a - beta, 3 * a - beta, a + 2 * b - beta]
    assert a >= 0 and min(lows) >= 0
    P = 111 * beta - 11 * a + 18 * b
    BI = (W + beta) * (L + 1) - 2 * beta
    Ap = 4 * b - a - beta
    exc = max(2 * beta, 4 * b - a + beta, max(Fr(0), ML(Ap, 2 * beta, L)) - Ap)
    T0pairs = 2 * exc + 2 * beta
    AQ = 3 * a - 2 * b - beta
    Jt = 3 * max(Fr(0), ML(AQ, 2 * beta, L)) + max(Fr(0), 3 * a - 2 * b + beta)
    tall = beta / L * (2 * Phi(c) + (1 - e) * (L - c - e) * psi(c))
    return P + BI - 2 * beta - T0pairs - Jt - tall

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 120
worst = None; n_t = 0
for L in range(5, LMAX + 1):
    for c in range(L + 1):
        for e in (0, 1):
            s = L - c - e
            if s < 0: continue
            for rho in (Fr(-s, L), Fr(s, L)):
                a = (4 * b + beta * rho) / 3
                m = margin(L, c, e, a); n_t += 1
                if worst is None or m < worst[0]: worst = (m, L, c, e, rho)
                if m <= 0: ok_all = False; print("FAIL", L, c, e, rho, m)
print(f"== final inequality: {n_t} tuples, 5 <= L <= {LMAX}; min margin {worst[0]} (= {float(worst[0]):.4f}) at (L,c,e,rho) = {worst[1:]}")

# ---------- 4. analytic tail ----------
def g(A, B):
    k = (A + B) / (2 * B)
    if k <= 0: return Fr(0)
    if k >= 1: return A
    return (A + B) ** 2 / (4 * B)
print("== tail L > LMAX: margin >= coef*L + const - 324*beta/L, coef/const concave in a, checked at a = 7/3, 17/3")
for a in (Fr(7, 3), Fr(17, 3)):
    W = 3 * a + 4 * b; Ap = 4 * b - a - beta; AQ = 3 * a - 2 * b - beta
    coef = W + beta - 2 * g(Ap, 2 * beta) - 3 * g(AQ, 2 * beta) - beta / 3
    const = (111 * beta - 11 * a + 18 * b + W + beta - 6 * beta
             - 2 * (2 * abs(Ap) + 4 * beta + abs(4 * b - a + beta))
             - 3 * (abs(AQ) + 2 * beta) - abs(3 * a - 2 * b + beta) - 50 * beta)
    tailmin = coef * (LMAX + 1) + const - 324 * beta / (LMAX + 1)
    good = coef > 0 and const > 0 and tailmin > 0
    ok_all &= good
    print(f"  a={a}: coef={coef} (~{float(coef):.4f}), const={const} (~{float(const):.3f}), value at L={LMAX+1}: {float(tailmin):.2f} {'ok' if good else 'FAIL'}")
print("C1 BUDGET-SEVENTEEN CHECK PASSED" if ok_all else "C1 BUDGET-SEVENTEEN CHECK FAILED")
sys.exit(0 if ok_all else 1)
