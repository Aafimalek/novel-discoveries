#!/usr/bin/env python3
"""Exact finite checks for fourteen-omissions.md (seven isolates, budget <= 14).

(1) closure minima by exhaustive branch and bound over all rank-3..5 traces;
(2) E_max(d) over all 2^21 graphs on seven points;
(3) the height-two slice maxima M_L(A,B), on the integer grid and by brute
    force over all union-closed height-<=2 families for L <= 4;
(4) the final inequalities (no deep triple / deep triple of slice height <= 2)
    over all admissible integer tuples, and the weighted sum for a deep triple
    of slice height three, all with Fractions.
"""
from fractions import Fraction as Fr

Q = 7
RANK = [bin(m).count("1") for m in range(1 << Q)]
HIGH = [m for m in range(1 << Q) if RANK[m] >= 3]
OMIT = [m for m in HIGH if RANK[m] <= 5]
SUBS = {v: [a for a in HIGH if a & v == a and a != v] for v in OMIT}


def mask(*p):
    return sum(1 << x for x in p)


def violation(missing):
    for v in missing:
        pres = [a for a in SUBS[v] if a not in missing]
        for i, a in enumerate(pres):
            for b in pres[i:]:
                if a | b == v:
                    return a, b
    return None


def min_omissions(required, forced_present=frozenset(), cap=30):
    best = [cap + 1]

    def go(missing):
        if len(missing) >= best[0]:
            return
        viol = violation(missing)
        if viol is None:
            best[0] = len(missing)
            return
        for x in set(viol):
            if x not in forced_present:
                go(missing | {x})

    go(frozenset(required))
    return best[0] if best[0] <= cap else None


def deep_fours(t):
    return {t | (1 << x) for x in range(Q) if not t >> x & 1}


def part1():
    out = []
    V = mask(0, 1, 2, 3, 4)
    v = min_omissions({V})
    out.append(f"missing five: {v}")
    assert v == 11
    for W in (mask(0, 1, 2, 3, 5), mask(0, 1, 2, 5, 6)):
        v = min_omissions({V, W})
        out.append(f"two fives (|V&W|={RANK[V & W]}): {v} (None = more than 30)")
        assert v is None or v >= 17
    T0 = mask(0, 1, 2)
    v = min_omissions(deep_fours(T0))
    out.append(f"deep triple: {v}")
    assert v == 13
    v = min_omissions(deep_fours(T0), {T0})
    out.append(f"present deep triple: {v}")
    assert v == 16
    for T1 in (mask(0, 1, 3), mask(0, 3, 4), mask(3, 4, 5)):
        v = min_omissions(deep_fours(T0) | deep_fours(T1))
        out.append(f"two deep triples (|T0&T1|={RANK[T0 & T1]}): {v}")
        assert v is None or v >= 19
    worst = min((min_omissions(deep_fours(T0) | {X}, cap=16) or 99)
                for X in OMIT if RANK[X] >= 4 and X not in deep_fours(T0))
    out.append(f"deep triple plus any further four or five: {worst} (99 = more than 16)")
    assert worst >= 15
    return out


def emax_table():
    pairs = [mask(i, j) for i in range(Q) for j in range(i + 1, Q)]
    triples = [c for c in range(1 << Q) if RANK[c] == 3]
    tri_of = [sum(1 << k for k, t in enumerate(triples) if t & p == p) for p in pairs]
    best = [0] * 36
    for g in range(1 << 21):
        cov, e, x, k = 0, 0, g, 0
        while x:
            if x & 1:
                cov |= tri_of[k]
                e += 1
            x >>= 1
            k += 1
        n = bin(cov).count("1")
        if e > best[n]:
            best[n] = e
    for d in range(1, 36):
        best[d] = max(best[d], best[d - 1])
    return best


def M(L, A, B):
    return max(A * b + Fr(B, L) * (b * (L - k) + k)
               for k in range(L + 1) for b in range(1, k + 2))


CLOSED = {(0, 1): lambda L: Fr(L, 4) + 1, (1, 1): lambda L: Fr(L + 2),
          (1, 2): lambda L: Fr(9 * L, 8) + 3, (-1, 2): lambda L: Fr(L, 8) + 1,
          (3, 2): lambda L: Fr(3 * L + 5)}


def families(L):
    n = 1 << L
    lt = lambda x, y: x != y and x & y == x
    for fm in range(1, 1 << n):
        fam = [s for s in range(n) if fm >> s & 1]
        st = set(fam)
        if any((x | y) not in st for x in fam for y in fam):
            continue
        if any(lt(x, y) and lt(y, z) for x in fam for y in fam for z in fam):
            continue
        yield fam


def part3():
    out = []
    for L in range(1, 120):
        for (A, B), f in CLOSED.items():
            assert M(L, A, B) <= f(L), (L, A, B)
    out.append("M_L(A,B) <= closed forms for 1 <= L < 120 (exact grid)")
    for L in range(1, 5):
        cnt = 0
        for fam in families(L):
            cnt += 1
            for (A, B) in CLOSED:
                s = sum(A + Fr(B * (L - bin(x).count("1")), L) for x in fam)
                assert s <= M(L, A, B)
        out.append(f"L={L}: {cnt} families, every slice sum <= M_L")
    return out


def part4(EM):
    out = []
    worst, cnt = None, 0
    for m in range(0, 15):
        for f in (0, 1):
            for a in range(0, m + 1):
                for d in range(0, m - a - f + 1):
                    if f and (a < 4 or d < 6):
                        continue
                    for r in range(0, 4):
                        for n in range(5 * r, d + 1):
                            for E in range(r, EM[d] + 1):
                                c = Fr(3 - a - 2 * f + n - (E - r))
                                s = Fr(4) - Fr(d - n, 4) - r
                                cnt += 1
                                assert s >= 0 and c + 5 * s > 0, (m, a, f, d, n, E, r)
                                if worst is None or c + 5 * s < worst[0]:
                                    worst = (c + 5 * s, (m, a, f, d, n, E, r))
    out.append(f"no deep triple: {cnt} tuples, min Psi at L=5 = {worst[0]} "
               f"at (m,a,f,d,n,E,r)={worst[1]}; all slopes >= 0")
    worst, cnt = None, 0
    for d in (9, 10):
        for r in range(0, 3):
            for n in range(4 * r, d + 1):
                for E in range(r, EM[d] + 1):
                    c = Fr(3 - 4 + n - (E - r))
                    s = Fr(4) - Fr(d - n, 4) - r
                    cnt += 1
                    assert s >= 0 and c + 5 * s > 0
                    if worst is None or c + 5 * s < worst[0]:
                        worst = (c + 5 * s, (d, n, E, r))
    out.append(f"deep triple, slice height <= 2: {cnt} tuples, min at L=5 = {worst[0]} "
               f"at (d,n,E,r)={worst[1]}")
    res = []
    for extra, adj in (("none", 0), ("side", 1), ("mixed", -1), ("J-triple", -3)):
        pside = 128 - 3 - 20 - 8 - adj
        for ein in range(0, 3):
            const, slope = Fr(pside + 9), Fr(11)
            const += 3 * Fr(-2)                 # pairs of T0 (constant parts)
            slope += ein * Fr(-9, 8)            # exceptional repeated pairs of T0
            const += 3 * Fr(-2) + Fr(-2)        # singletons of T0, empty trace
            if extra == "J-triple":
                const += 3 * Fr(-5) + Fr(-2)
                slope += Fr(-3)
            else:
                const += 4 * Fr(-5)
            const += Fr(-3)                     # J
            slope += Fr(-9, 8)
            const += 12 * Fr(-1)                # fours with three J-points
            slope += 12 * Fr(-1, 8)
            assert slope >= 0 and const + 5 * slope > 0
            res.append((const + 5 * slope, const, slope, extra, ein))
    lo = min(res)
    out.append(f"deep triple, slice height three: weakest bound {lo[1]} + {lo[2]} L "
               f"(extra omission={lo[3]}, exceptional pairs in T0={lo[4]})")
    return out


if __name__ == "__main__":
    print("== closure minima")
    for line in part1():
        print("  " + line)
    print("== E_max(d)")
    EM = emax_table()
    print("  " + " ".join(f"{d}:{EM[d]}" for d in range(36)))
    assert EM[:15] == [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4]
    print("== slice maxima")
    for line in part3():
        print("  " + line)
    print("== final inequalities")
    for line in part4(EM):
        print("  " + line)
    print("ALL BUDGET-FOURTEEN CHECKS PASSED")
