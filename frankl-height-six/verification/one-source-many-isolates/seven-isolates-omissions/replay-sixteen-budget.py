#!/usr/bin/env python3
"""Exact finite checks for sixteen-omissions.md (seven isolates, budget <= 16).

Reuses the exhaustive closure solver, E_max sweep and slice maxima of
replay-fourteen-budget.py (same directory) and adds the new closure minima and
the final inequalities of the antichain bound (A) and the special cases.
"""
import importlib.util
import os
from fractions import Fraction as Fr

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("r14", os.path.join(here, "replay-fourteen-budget.py"))
r14 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r14)
mask, RANK, OMIT = r14.mask, r14.RANK, r14.OMIT
min_omissions, deep_fours = r14.min_omissions, r14.deep_fours


def closure():
    out = []
    T0 = mask(0, 1, 2)
    D = deep_fours(T0)
    v = min_omissions(D, {T0}, cap=20)
    out.append(f"present deep triple: {v}")
    assert v == 16
    worst = min((min_omissions(D | {V}, cap=18) or 99) for V in OMIT if RANK[V] == 5)
    out.append(f"deep triple and a missing five: {worst} (99 = more than 18)")
    assert worst >= 17
    worst = min((min_omissions(D | {F}, cap=16) or 99) for F in OMIT
                if RANK[F] == 4 and F not in D)
    out.append(f"deep triple and a further missing four: {worst}")
    assert worst >= 15
    for T1 in (mask(0, 1, 3), mask(0, 3, 4), mask(3, 4, 5)):
        v = min_omissions(D | deep_fours(T1))
        assert v is None or v >= 19
    out.append("two deep triples: at least 19")
    star = {t for t in range(1 << 7) if RANK[t] == 3 and t & 1}
    v = min_omissions(star)
    out.append(f"star (all 15 triples through one point): {v}")
    assert v == 15
    worst = min((min_omissions(star | {X}, cap=17) or 99) for X in OMIT if RANK[X] >= 4)
    out.append(f"star and a missing four or five: {worst}")
    assert worst >= 16
    worst5 = min((min_omissions(star | {X}, cap=17) or 99) for X in OMIT if RANK[X] == 5)
    out.append(f"star and a missing five: {worst5} (99 = more than 17)")
    assert worst5 >= 17
    return out


def final(EM):
    out = []
    # (N) ordinary configurations, bound (A) with t = d - 5r
    worst, cnt = None, 0
    for m in range(0, 17):
        for f in (0, 1):
            for a in range(0, m + 1):
                for d in range(0, m - a - f + 1):
                    if f and (a < 4 or d < 6):
                        continue
                    for r in range(0, 4):
                        if 5 * r > d:
                            continue
                        for E in range(r, EM[d] + 1):
                            t = d - 5 * r
                            c = Fr(32) - a - 2 * f - Fr(3, 5) * d - E
                            s = Fr(4) - Fr(t, 4) - r
                            cnt += 1
                            assert s >= 0 and c + 5 * s > 0, (m, a, f, d, E, r)
                            if worst is None or c + 5 * s < worst[0]:
                                worst = (c + 5 * s, (m, a, f, d, E, r))
    out.append(f"(N) {cnt} tuples; min at L=5 = {worst[0]} at (m,a,f,d,E,r)={worst[1]}")
    # (D2) deep triple, slice height <= 2: a in 4..6, d <= 16-a, t <= d-4r
    worst, cnt = None, 0
    for a in range(4, 7):
        for d in range(9, 16 - a + 1):
            for r in range(0, 4):
                if 4 * r > d:
                    continue
                for E in range(r, EM[d] + 1):
                    c = Fr(32) - a - Fr(3, 5) * d - E
                    s = Fr(4) - Fr(d - 4 * r, 4) - r
                    cnt += 1
                    assert s >= 0 and c + 5 * s > 0
                    if worst is None or c + 5 * s < worst[0]:
                        worst = (c + 5 * s, (a, d, E, r))
    out.append(f"(D2) {cnt} tuples; min at L=5 = {worst[0]} at (a,d,E,r)={worst[1]}")
    # (D3) deep triple, slice height three: weighted sum
    res = []
    for pside, repJ in ((92, 0), (98, 1)):
        for ein in range(0, 3):
            const = Fr(pside) + 9 - 6 - 8 - 20 - 3 - 12
            slope = Fr(11) - Fr(9, 8) * ein - Fr(9, 8) - Fr(3, 2) - 3 * repJ
            assert slope >= 0 and const + 5 * slope > 0
            res.append((const + 5 * slope, const, slope))
    lo = min(res)
    out.append(f"(D3) weakest weighted bound {lo[1]} + {lo[2]} L")
    # (P) present deep triple
    for r in range(0, 4):
        const = Fr(67) - 4 - (35 - Fr(2, 5) * 13) - 6 - 13
        slope = Fr(4) - Fr(13 - 5 * r, 4) - r
        assert slope >= 0 and const + 5 * slope > 0
    out.append(f"(P) bound {const} + (3/4 + r/4) L")
    # (X) star, x not repeated; and x repeated
    for d, a in ((15, 0), (16, 0), (15, 1)):
        for r in (0, 1):
            const = Fr(32) - a - Fr(3, 5) * d - 6 - 2
            slope = Fr(4) - Fr(d - 5 * r, 4) - r
            assert slope >= 0 and const + 5 * slope > 0
    out.append("(X) star, centre not repeated: positive; centre repeated: 63 + 2L")
    for L in range(5, 400):
        assert 67 + 4 * L - 1 - 1 - (2 * L + 1) - 1 > 0
        assert r14.M(L, 2, 1) <= 2 * L + 3
    return out


if __name__ == "__main__":
    print("== closure minima")
    for line in closure():
        print("  " + line)
    EM = r14.emax_table()
    print("== E_max(d) = " + " ".join(f"{d}:{EM[d]}" for d in range(18)))
    assert EM[15] == EM[16] == 6
    print("== final inequalities")
    for line in final(EM):
        print("  " + line)
    print("ALL BUDGET-SIXTEEN CHECKS PASSED")
