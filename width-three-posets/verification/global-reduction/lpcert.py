"""The most general rank-pooling certificate at a cut, decided by an exact LP.

Fix a good pair (a, b), its branch S (m labels) and a proper ideal D of S with
b in D.  Under 'no balanced label' every label of D is low (Pr(a<z) < 1/3) and
every label of S \\ D is high (> 2/3).  For each linear extension sigma of S the
conditional bin masses q_0 >= q_1 >= ... >= q_m (labels of S before a) are
antitone (swap injection), so with delta_k = q_{k-1} - q_k >= 0,

    Pr(a < z) = sum_sigma sum_{k=1}^{m+1} delta_{sigma,k} min(pos_sigma z, k),
    1         = sum_sigma sum_k delta_{sigma,k} k.

The relaxation 'arbitrary delta >= 0' is refuted (Motzkin/Gordan) iff there are
weights y >= 0, not all zero, with, for every sigma and k,

    sum_{h not in D} y_h (3 min(pos h, k) - 2k) + sum_{l in D} y_l (k - 3 min(pos l, k)) <= 0.

`lp_certificate` decides this exactly (Fraction simplex, Bland's rule) and returns
y or None.  SingleCertificate and WeightedCertificate are special cases (they
bound positions through static gates, which hold for every sigma), so every
Lean-certified cut is LP-certified; the converse fails in general.
"""
from fractions import Fraction
from itertools import permutations


def linear_extensions(S, down):
    """All linear extensions of the subposet on the list S (as tuples)."""
    idx = {z: i for i, z in enumerate(S)}
    preds = [sum(1 << idx[w] for w in S if (down[z] >> w) & 1) for z in S]
    out = []
    n = len(S)

    def rec(placed, seq):
        if len(seq) == n:
            out.append(tuple(seq))
            return
        for i in range(n):
            if not (placed >> i) & 1 and preds[i] & ~placed == 0:
                seq.append(S[i])
                rec(placed | (1 << i), seq)
                seq.pop()

    rec(0, [])
    return out


def simplex_max(rows, nvars):
    """max sum(y) s.t. rows . y <= 0, sum(y) <= 1, y >= 0.  Exact, Bland's rule.
    Returns an optimal y (list of Fractions)."""
    # dictionary: basic_i = rhs_i - sum_j coef_ij * nonbasic_j
    m = len(rows) + 1
    coef = [[Fraction(c) for c in r] for r in rows] + [[Fraction(1)] * nvars]
    rhs = [Fraction(0)] * len(rows) + [Fraction(1)]
    obj = [Fraction(1)] * nvars          # objective = obj . nonbasic + const
    const = Fraction(0)
    nonbasic = list(range(nvars))         # variable ids: 0..nvars-1 are y, nvars+i slack i
    basic = [nvars + i for i in range(m)]
    while True:
        enter = None
        for j in sorted(range(nvars), key=lambda j: nonbasic[j]):
            if obj[j] > 0:
                enter = j
                break
        if enter is None:
            break
        leave, best = None, None
        for i in range(m):
            if coef[i][enter] > 0:
                ratio = rhs[i] / coef[i][enter]
                if best is None or ratio < best or (ratio == best and basic[i] < basic[leave]):
                    leave, best = i, ratio
        if leave is None:
            raise ValueError("unbounded")
        piv = coef[leave][enter]
        # express entering variable from leaving row
        row = [c / piv for c in coef[leave]]
        row[enter] = 1 / piv
        r0 = rhs[leave] / piv
        for i in range(m):
            if i == leave:
                continue
            f = coef[i][enter]
            if f != 0:
                coef[i] = [c - f * rc for c, rc in zip(coef[i], row)]
                coef[i][enter] = -f / piv
                rhs[i] -= f * r0
        f = obj[enter]
        obj = [c - f * rc for c, rc in zip(obj, row)]
        obj[enter] = -f / piv
        const += f * r0
        coef[leave], rhs[leave] = row, r0
        basic[leave], nonbasic[enter] = nonbasic[enter], basic[leave]
    y = [Fraction(0)] * nvars
    for i, v in enumerate(basic):
        if v < nvars:
            y[v] = rhs[i]
    return y, const


def lp_certificate(S, D, down, exts=None, extra=()):
    """S: branch list, D: set of labels (ideal). Returns weights dict or None.

    `extra` is a list of ordered pairs (u, w) of branch labels; each adds the
    hypothesis Pr(u before w) > 2/3, i.e. the constraint
    sum_sigma [u <_sigma w] sum_k delta_{sigma,k} k > (2/3) sum delta k,
    with its own nonnegative multiplier (coefficient 3k[u<w] - 2k)."""
    if exts is None:
        exts = linear_extensions(S, down)
    m = len(S)
    rows = set()
    for sigma in exts:
        pos = {z: i + 1 for i, z in enumerate(sigma)}
        for k in range(1, m + 2):
            rows.add(tuple([(k - 3 * min(pos[z], k)) if z in D else (3 * min(pos[z], k) - 2 * k)
                            for z in S] +
                           [3 * k * (pos[u] < pos[w]) - 2 * k for (u, w) in extra]))
    y, val = simplex_max(sorted(rows), m + len(extra))
    if val == 0:
        return None
    assert val == 1
    for r in rows:                         # exact re-check of the certificate
        assert sum(c * w for c, w in zip(r, y)) <= 0
    return dict(zip(list(S) + [tuple(p) for p in extra], y))
