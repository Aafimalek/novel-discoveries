"""Exact rational Farkas certificates for small systems A x <= b (x free).

farkas(rows, n, hint) returns {row_index: Fraction y} with y >= 0,
sum_i y_i A_i = 0 and sum_i y_i b_i = -1, or None if none exists among the
candidate rows.  Solved by a dense phase-1 simplex in Fractions (Bland's rule).
"""
from fractions import Fraction as F


def _phase1(cols, rhs):
    """Find z >= 0 with sum_j z_j cols[j] = rhs (cols: list of equal-length lists)."""
    m = len(rhs)
    k = len(cols)
    # Make rhs nonnegative.
    sign = [(-1 if r < 0 else 1) for r in rhs]
    T = [[sign[i] * cols[j][i] for j in range(k)] + [F(1) if a == i else F(0) for a in range(m)] + [sign[i] * rhs[i]]
         for i in range(m)]
    basis = [k + i for i in range(m)]
    width = k + m
    # objective: minimise sum of artificials -> reduced costs
    while True:
        # cost row: c_j - z_j where c = 1 on artificials; z_j = sum over rows with artificial basis
        red = []
        for j in range(width):
            cj = F(1) if j >= k else F(0)
            zj = sum(T[i][j] * (F(1) if basis[i] >= k else F(0)) for i in range(m))
            red.append(cj - zj)
        enter = next((j for j in range(width) if red[j] < 0), None)
        if enter is None:
            break
        ratios = [(T[i][-1] / T[i][enter], basis[i], i) for i in range(m) if T[i][enter] > 0]
        if not ratios:
            return None  # unbounded cannot happen for phase 1
        _, _, r = min(ratios)
        piv = T[r][enter]
        T[r] = [v / piv for v in T[r]]
        for i in range(m):
            if i != r and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [a - f * b for a, b in zip(T[i], T[r])]
        basis[r] = enter
    if any(basis[i] >= k and T[i][-1] != 0 for i in range(m)):
        return None
    z = [F(0)] * k
    for i in range(m):
        if basis[i] < k:
            z[basis[i]] = T[i][-1]
    return z


def farkas(rows, n, hint=None):
    """rows: list of (coeff list length n of Fractions/ints, rhs). Returns dict or None."""
    cand = sorted(set(hint)) if hint else None
    for J in ([cand] if cand else []) + [list(range(len(rows)))]:
        cols = [[F(a) for a in rows[j][0]] + [F(rows[j][1])] for j in J]
        rhs = [F(0)] * n + [F(-1)]
        z = _phase1(cols, rhs)
        if z is not None:
            y = {J[t]: v for t, v in enumerate(z) if v}
            assert check(rows, n, y)
            return y
    return None


def check(rows, n, y):
    tot = [F(0)] * n
    b = F(0)
    for i, v in y.items():
        v = F(v)
        if v < 0:
            return False
        co, r = rows[i]
        for j in range(n):
            tot[j] += v * F(co[j])
        b += v * F(r)
    return all(t == 0 for t in tot) and b < 0
