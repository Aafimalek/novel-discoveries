#!/usr/bin/env python3
"""Exact finite checks for twelve-omissions.md (seven isolates, budget <= 12).

Three independent parts, all exact (integers / Fractions):

  (1) Closure minima.  P is a union-closed family of isolate traces on q=7
      points containing every trace of rank >= 6.  For a prescribed set R of
      traces of rank 3..5 that must be absent (and optionally a set that must
      be present) we compute the minimum number of absent traces of rank >= 3
      by exhaustive branch and bound (a violation "V absent, A,B present,
      A|B = V" is repaired by deleting A or B).  Lower traces never need to be
      present, so they are treated as absent and cost nothing.

  (2) Height-two slice sums.  For every union-closed family of leaf sets of
      height <= 2 on L <= 4 leaves (brute force over all families) we check
          sum_X (c + mu(X)/L) <= (k+1)c + ((k+1)(L-k)+k)/L <= bound_c(L),
      bound_0 = L/4+1 and bound_1 = L+2, where mu = #missing leaves and k is
      the number of leaves of the maximum.

  (3) The final inequality of twelve-omissions.md over every admissible
      integer parameter tuple, as an affine function of L >= 5.
"""
from fractions import Fraction
from itertools import combinations

Q = 7
FULL = (1 << Q) - 1
RANK = [bin(m).count("1") for m in range(1 << Q)]
HIGH = [m for m in range(1 << Q) if 3 <= RANK[m]]           # ranks 3..7
OMITTABLE = [m for m in HIGH if RANK[m] <= Q - 2]          # ranks 3..5
SUBS = {v: [a for a in HIGH if a & v == a and a != v] for v in OMITTABLE}


def violation(missing):
    for v in missing:
        pres = [a for a in SUBS[v] if a not in missing]
        for i, a in enumerate(pres):
            for b in pres[i:]:
                if a | b == v:
                    return a, b
    return None


def min_omissions(required, forced_present=frozenset(), cap=20):
    """Minimum |missing| over union-closed completions (None if > cap)."""
    best = [cap + 1]

    def go(missing):
        if len(missing) >= best[0]:
            return
        viol = violation(missing)
        if viol is None:
            best[0] = len(missing)
            return
        for x in set(viol):
            if x not in forced_present and RANK[x] <= Q - 2:
                go(missing | {x})

    go(frozenset(required))
    return best[0] if best[0] <= cap else None


def mask(*pts):
    return sum(1 << p for p in pts)


def part1():
    out = []
    five = mask(0, 1, 2, 3, 4)
    m = min_omissions({five})
    out.append(f"one missing five: min omissions = {m} (claim 11)")
    assert m == 11
    five2 = mask(0, 1, 2, 3, 5)
    five3 = mask(0, 1, 2, 5, 6)
    for f2 in (five2, five3):
        m = min_omissions({five, f2})
        out.append(f"two missing fives |V1&V2|={RANK[five & f2]}: min = {m} (claim > 12; None means > 20)")
        assert m is None or m > 12
    t = mask(0, 1, 2)
    fours = [t | (1 << x) for x in range(3, 7)]
    m = min_omissions(set(fours))
    out.append(f"triple with all four fours missing: min = {m} (claim 13)")
    assert m == 13
    m = min_omissions(set(fours), forced_present={t})
    out.append(f"  ... with that triple present: min = {m} (claim 16)")
    assert m == 16
    # a four with all three five-extensions missing (would need f >= 3)
    f4 = mask(0, 1, 2, 3)
    fives = [f4 | (1 << x) for x in range(4, 7)]
    m = min_omissions(set(fives), forced_present={f4})
    out.append(f"present four with all fives missing: min = {m} (claim > 12; None means > 20)")
    assert m is None or m > 12
    return out


def union_closed_height2_families(L):
    """All nonempty union-closed families of subsets of range(L), height<=2."""
    subsets = list(range(1 << L))
    fams = []
    for fam_mask in range(1, 1 << (1 << L)):
        fam = [s for s in subsets if fam_mask >> s & 1]
        fs = set(fam)
        if any((x | y) not in fs for x in fam for y in fam):
            continue
        # height <= 2: no strict chain x < y < z
        ok = True
        for x in fam:
            for y in fam:
                if x != y and x & y == x:
                    for z in fam:
                        if z != y and y & z == y:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            fams.append(fam)
    return fams


def part2():
    out = []
    for L in range(1, 5):
        fams = union_closed_height2_families(L)
        worst = {0: Fraction(0), 1: Fraction(0)}
        for fam in fams:
            top = max(fam, key=lambda s: bin(s).count("1"))
            k = bin(top).count("1")
            for c in (0, 1):
                s = sum(c + Fraction(L - bin(x).count("1"), L) for x in fam)
                mid = (k + 1) * c + Fraction((k + 1) * (L - k) + k, L)
                bound = Fraction(L, 4) + 1 if c == 0 else Fraction(L + 2)
                assert s <= mid <= bound, (L, fam, c)
                worst[c] = max(worst[c], s)
        out.append(f"L={L}: {len(fams)} height-<=2 union-closed families; "
                   f"max sum(mu/L)={worst[0]} <= {Fraction(L, 4) + 1}, "
                   f"max sum(1+mu/L)={worst[1]} <= {L + 2}")
    # the real-variable maxima used in the text, checked on the integer grid
    for L in range(1, 200):
        for k in range(L + 1):
            assert Fraction((k + 1) * (L - k) + k, L) <= Fraction(L, 4) + 1
            assert (k + 1) + Fraction((k + 1) * (L - k) + k, L) <= L + 2
    out.append("grid check of both maxima for 1 <= L < 200: ok")
    return out


def g_affine(a, f, d, n, Eo, r):
    """Psi lower bound 3 + 4L - a - 2f + n - (d-n)L/4 - Eo - rL as (const, slope)."""
    const = Fraction(3 - a - 2 * f + n - Eo)
    slope = Fraction(4) - Fraction(d - n, 4) - r
    return const, slope


def part3():
    count, worst = 0, None
    for f in (0, 1):
        for a in range(0, 13):
            for d in range(0, 13 - a - f):
                if f == 1 and (a < 4 or d < 6):
                    continue
                for r in range(0, 4):
                    for n in range(5 * r, d + 1):
                        for E in range(r, 8):
                            if 5 * E > 3 * d:
                                continue
                            Eo = E - r
                            const, slope = g_affine(a, f, d, n, Eo, r)
                            val5 = const + 5 * slope
                            count += 1
                            assert slope >= 0 and val5 > 0, (a, f, d, n, Eo, r)
                            if worst is None or val5 < worst[0]:
                                worst = (val5, slope, (a, f, d, n, Eo, r))
    return [f"{count} parameter tuples; min value at L=5 is {worst[0]} "
            f"(slope {worst[1]}) at (a,f,d,n,Eo,r)={worst[2]}; all slopes >= 0"]


if __name__ == "__main__":
    for title, part in (("closure minima", part1), ("slice sums", part2),
                        ("final inequality", part3)):
        print(f"== {title}")
        for line in part():
            print("  " + line)
    print("ALL BUDGET-TWELVE CHECKS PASSED")
