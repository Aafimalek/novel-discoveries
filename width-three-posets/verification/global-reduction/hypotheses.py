"""Exact evaluation of the hypotheses of `exists_balanced_of_cut_certificates`.

For a poset `down` (bitmask tuple, see posets.py) and an ordered pair (a, b):

  incomparable : a != b, not b <= a, not a < b      (hba, hab)
  good         : every z < a has z < b               (hd)
  half         : 2 c(b) <= t                         (half, as in Lean)
  weakhalf     : 3 c(b) <= 2 t                       (b low or balanced)
  maxima       : the branch has at most two maximal labels
  certificates : every proper branch ideal D with b in D has
                 SingleCertificate or WeightedCertificate (Lean definitions).

c(z) = number of linear extensions with a before z, t = number of linear
extensions; all counts are exact integers.  Certificates are static and are
evaluated exactly with Fractions; the weighted certificate's integer weights
(p, q) exist iff a rational lambda = p/(p+q) in [0, 1] satisfies both linear
inequalities, which is decided exactly as an interval intersection.
"""
from fractions import Fraction
from posets import bits, ups, ideals


def popcount(m):
    return bin(m).count("1")


def extension_counts(down):
    """Return (t, N) with N[a][b] = #linear extensions with a before b."""
    n = len(down)
    full = (1 << n) - 1
    # Every transition adds one bit, so ordinary mask order is topological.
    ids = sorted(ideals(down))
    successors = {
        I: [(v, I | (1 << v)) for v in bits(full ^ I) if not down[v] & ~I]
        for I in ids
    }
    f = dict.fromkeys(ids, 0)
    f[0] = 1
    for I in ids:
        for _, J in successors[I]:
            f[J] += f[I]
    g = {full: 1}
    for I in reversed(ids[:-1]):
        g[I] = sum(g[J] for _, J in successors[I])
    N = [[0] * n for _ in range(n)]
    for I in ids:
        for v, J in successors[I]:
            # Each extension with v before w contributes at the unique edge
            # that first inserts v, while w is still outside the ideal.
            contrib = f[I] * g[J]
            for w in bits(full ^ J):
                N[v][w] += contrib
    return g[0], N


def has_balanced(t, N, down):
    n = len(down)
    up = ups(down)
    for a in range(n):
        for b in range(a + 1, n):
            if (down[a] | up[a]) >> b & 1:
                continue
            if t <= 3 * N[a][b] <= 2 * t:
                return True
    return False


class Branch:
    def __init__(self, down, up, a, b):
        n = len(down)
        self.S = [z for z in range(n)
                  if (z == b or (down[z] >> b) & 1) and not (down[z] >> a) & 1]
        S = self.S
        self.mask = sum(1 << z for z in S)
        self.down = down
        self.lower = {z: sum(1 << w for w in S if w == z or (down[z] >> w) & 1) for z in S}
        self.upper = {x: popcount(self.mask & ~up[x]) for x in S}  # |pooledUpper x|

    def earlier(self, x, y):  # |earlierGate x y| = #{z in S : not x < z, not y <= z}
        up_x = sum(1 << z for z in self.S if (self.down[z] >> x) & 1)
        ge_y = sum(1 << z for z in self.S if z == y or (self.down[z] >> y) & 1)
        return popcount(self.mask & ~up_x & ~ge_y)

    def maximal(self):
        return [z for z in self.S
                if not any((self.down[w] >> z) & 1 for w in self.S)]

    def ideals(self):
        return ideals(self.down, self.mask)


def anchor_data(br, D):
    """Best single credit and best clipped weighted budget K over anchors u, v in D."""
    els = bits(D)
    best_credit = 0
    best_K = None
    for i, u in enumerate(els):
        Lu = br.lower[u]
        for v in els[i:]:
            Lv = br.lower[v]
            U = popcount(Lu | Lv)
            du, dv = popcount(Lu), popcount(Lv)
            best_credit = max(best_credit, min(du, dv) + U)
            al, be = U - du, U - dv
            if al + be > 0:
                K = 2 * U - Fraction(2 * al * be, al + be)
                if best_K is None or K > best_K:
                    best_K = K
    return best_credit, best_K


def lam_interval(c0, c1, K):
    """{lam in [0,1] : c0 + lam (c1 - c0) <= K} as (lo, hi) or None."""
    lo, hi = Fraction(0), Fraction(1)
    slope = c1 - c0
    if slope == 0:
        return (lo, hi) if c0 <= K else None
    root = Fraction(K - c0) / slope
    if slope > 0:
        hi = min(hi, root)
    else:
        lo = max(lo, root)
    return (lo, hi) if lo <= hi else None


def certificate(br, D):
    """Return a description of a Lean CutCertificate at D, or None."""
    outside = [z for z in br.S if not (D >> z) & 1]
    credit, K = anchor_data(br, D)
    for x in outside:
        if br.upper[x] <= credit:
            return ("single", x)
    if K is None:
        return None
    for x in outside:
        for y in outside:
            if x == y:
                continue
            # lam * E(x,y) + (1-lam) Up(y) <= K  and  lam * Up(x) + (1-lam) E(y,x) <= K
            i1 = lam_interval(br.upper[y], br.earlier(x, y), K)
            i2 = lam_interval(br.earlier(y, x), br.upper[x], K)
            if i1 and i2 and max(i1[0], i2[0]) <= min(i1[1], i2[1]):
                return ("weighted", x, y)
    return None


def pair_report(down, up, t, N, a, b, want_cuts=False):
    """Hypothesis status for the ordered pair (a, b); None if not incomparable."""
    if a == b or (down[a] >> b) & 1 or (down[b] >> a) & 1:
        return None
    rep = {"good": down[a] & ~down[b] == 0,
           "half": 2 * N[a][b] <= t,
           "weakhalf": 3 * N[a][b] <= 2 * t,
           "p": Fraction(N[a][b], t)}
    br = Branch(down, up, a, b)
    rep["branch"] = br.S
    rep["maxima"] = len(br.maximal()) <= 2
    failing = []
    for D in br.ideals():
        if D == 0 or D == br.mask:
            continue
        if certificate(br, D) is None:
            failing.append(D)
            if not want_cuts:
                break
    rep["certificates"] = not failing
    rep["failing_cuts"] = failing
    return rep
