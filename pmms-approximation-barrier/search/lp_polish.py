"""Exact local improvement (sequential LP with re-blaming) of PMMS-impossibility instances.

For n agents and m goods, ALL n^m allocations are included.  For each allocation X we fix a
'blame' witness (i, j, T) with T a subset of S = X_i u X_j, and require
    v_i(X_i) <= a * v_i(T)   and   v_i(X_i) <= a * v_i(S \\ T),
which certifies alpha(X) <= a.  With a fixed, this is an LP in the valuations; we bisect on a.
Each round is monotone: the new instance's best alpha is <= the LP's a.
"""
import numpy as np, itertools, sys, json
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def all_allocs(n, m):
    A = np.array(list(itertools.product(range(n), repeat=m)), dtype=np.int64)  # (N, m)
    masks = np.zeros((A.shape[0], n), dtype=np.int64)
    for i in range(n):
        masks[:, i] = ((A == i) * (1 << np.arange(m))).sum(axis=1)
    return masks


def subset_tables(vrow, m):
    full = 1 << m
    sums = np.zeros(full)
    for S in range(1, full):
        b = (S & -S).bit_length() - 1
        sums[S] = sums[S & (S - 1)] + vrow[b]
    mu = np.zeros(full); bestT = np.zeros(full, dtype=np.int64)
    for S in range(full):
        # enumerate subsets T of S
        T = S; bm = -1.0; bt = 0
        while True:
            x = min(sums[T], sums[S ^ T])
            if x > bm:
                bm, bt = x, T
            if T == 0:
                break
            T = (T - 1) & S
        mu[S] = bm; bestT[S] = bt
    return sums, mu, bestT


def evaluate(v, masks):
    n, m = v.shape
    tabs = [subset_tables(v[i], m) for i in range(n)]
    N = masks.shape[0]
    best_ratio = np.full(N, np.inf)
    blame = np.zeros((N, 3), dtype=np.int64)  # i, j, T
    for i in range(n):
        sums, mu, bestT = tabs[i]
        own = sums[masks[:, i]]
        for j in range(n):
            if j == i:
                continue
            S = masks[:, i] | masks[:, j]
            mm = mu[S]
            with np.errstate(divide="ignore", invalid="ignore"):
                r = np.where(mm > 0, own / np.where(mm > 0, mm, 1), np.inf)
            upd = r < best_ratio
            best_ratio[upd] = r[upd]
            blame[upd, 0] = i; blame[upd, 1] = j; blame[upd, 2] = bestT[S][upd]
    return best_ratio.max(), best_ratio, blame


def lp_round(v, masks, blame, a_hi, a_lo):
    n, m = v.shape
    N = masks.shape[0]
    nv = n * m + 1
    # rows: for each allocation two rows: own - a*T + d <= 0 ; own - a*(S\T) + d <= 0
    def bits(x):
        return np.array([(x >> g) & 1 for g in range(m)], dtype=float)
    own_rows = np.zeros((N, nv)); T_rows = np.zeros((N, nv)); R_rows = np.zeros((N, nv))
    for k in range(N):
        i, j, T = blame[k]
        S = masks[k, i] | masks[k, j]
        own_rows[k, i * m:(i + 1) * m] = bits(masks[k, i])
        T_rows[k, i * m:(i + 1) * m] = bits(T)
        R_rows[k, i * m:(i + 1) * m] = bits(S & ~T)
    A_eq = np.zeros((n, nv));
    for i in range(n):
        A_eq[i, i * m:(i + 1) * m] = 1
    c = np.zeros(nv); c[-1] = -1
    bounds = [(0, None)] * (n * m) + [(None, 1)]

    def solve(a):
        A = np.vstack([own_rows - a * T_rows, own_rows - a * R_rows])
        A[:, -1] = 1
        r = linprog(c, A_ub=csr_matrix(A), b_ub=np.zeros(2 * N), A_eq=A_eq, b_eq=np.ones(n),
                    bounds=bounds, method="highs")
        if r.status != 0:
            return None, -1
        return r.x, r.x[-1]

    lo, hi = a_lo, a_hi
    xbest = None
    x, d = solve(hi)
    if x is None or d < -1e-12:
        return None, hi
    xbest = x
    for _ in range(30):
        mid = (lo + hi) / 2
        x, d = solve(mid)
        if x is not None and d >= 0:
            hi, xbest = mid, x
        else:
            lo = mid
    return xbest[:n * m].reshape(n, m), hi


def run(v0, rounds=20, verbose=True):
    v = np.array(v0, dtype=float)
    v = v / v.sum(axis=1, keepdims=True)
    n, m = v.shape
    masks = all_allocs(n, m)
    a, br, blame = evaluate(v, masks)
    if verbose:
        print("start alpha", a, flush=True)
    stall = 0
    for rd in range(rounds):
        nvv, ahat = lp_round(v, masks, blame, a, 0.5)
        if nvv is None:
            break
        a2, br2, blame2 = evaluate(nvv, masks)
        if verbose:
            print(f"round {rd}: LP a={ahat:.9f} true alpha={a2:.9f}", flush=True)
        stall = stall + 1 if a2 > a - 1e-9 else 0
        if a2 <= a + 1e-12:
            v, a, blame = nvv, a2, blame2
        if stall >= 2:
            break
    return v, a


if __name__ == "__main__":
    v0 = json.loads(sys.argv[1])
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    v, a = run(v0, rounds)
    print("FINAL alpha", a)
    print(json.dumps(v.tolist()))
