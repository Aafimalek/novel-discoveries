#!/usr/bin/env python3
"""Exhaustive exact checks of the finite configurations in the budget-eight
extension of the seven-isolate omission bound (see eight-omissions.md).

Ground set: 7 isolates.  R = repeat triples (omitted, repeated avoiding slice),
F = omitted fours.  Constraints taken from the written proof:
  (J) two repeat triples meeting in two points have an omitted four as union;
  (M) every omitted four contains at least three omitted triples.
r5 = number of distinct rank-5 unions of repeat pairs meeting in one point
     (each is a present five in B, score weight 3);
u4 = number of omitted fours realised as a union of two repeat triples
     (each cancels that four's -1).
Omitted fours are enumerated up to the symmetric group S7.
"""
from itertools import combinations

N = 7
T3 = [frozenset(c) for c in combinations(range(N), 3)]
F4 = [frozenset(c) for c in combinations(range(N), 4)]


def four_orbits(a):
    """Representatives of a-sets of fours up to S7 (a <= 2)."""
    if a == 0:
        return [()]
    if a == 1:
        return [(F4[0],)]
    reps = {}
    for g in F4[1:]:
        reps.setdefault(len(F4[0] & g), (F4[0], g))
    return list(reps.values())


def repeat_sets(t, F):
    """All t-sets of triples satisfying (J), by backtracking."""
    out = []

    def go(start, chosen):
        if len(chosen) == t:
            out.append(tuple(chosen))
            return
        for i in range(start, len(T3)):
            x = T3[i]
            if all(len(x & y) != 2 or (x | y) in F for y in chosen):
                chosen.append(x)
                go(i + 1, chosen)
                chosen.pop()
    go(0, [])
    return out


def gain(R, F):
    r5 = {x | y for x, y in combinations(R, 2) if len(x & y) == 1}
    u4 = {x | y for x, y in combinations(R, 2) if len(x & y) == 2}
    assert u4 <= set(F)
    return 3 * len(r5) + len(u4), len(r5), len(u4)


def admissible(R, F, extra):
    others = [x for x in T3 if x not in R]
    for e in range(extra + 1):
        for X in combinations(others, e):
            miss = set(R) | set(X)
            if all(sum(m <= f for m in miss) >= 3 for f in F):
                return True
    return False


def scan(t, a, extra):
    count, best = 0, None
    for F in four_orbits(a):
        for R in repeat_sets(t, set(F)):
            if not admissible(R, F, extra):
                continue
            count += 1
            g = gain(R, F)
            if best is None or g < best[0]:
                best = (g, [sorted(r) for r in R], [sorted(f) for f in F])
    return count, best


def main():
    n8, _ = scan(8, 0, 0)
    print(f"(P) t=8, a=0: {n8} repeat sets (packing bound forbids 8)")
    assert n8 == 0
    # Budget eight: t + a <= 8, a <= 2, t <= 7.  New cases beyond budget 7:
    # (t,a,extra non-repeat omitted triples, required min of 3*r5+u4)
    # t=5,a=2 (d<=6): S >= 2L-10 + g, need g >= 1 at L=5.
    # t=6,a=2 (d=6):  S >= L-10 + g,  need g >= 6 at L=5.
    # t=7,a=1 (d=7):  S >= -9 + g,    need g >= 10.
    for t, a, extra, need in [(5, 2, 1, 1), (6, 2, 0, 6), (7, 1, 0, 10)]:
        n, best = scan(t, a, extra)
        print(f"t={t} a={a} extra<={extra}: {n} admissible configurations; "
              f"min (3*r5+u4, r5, u4) = {best[0] if best else None}; need >= {need}")
        if best:
            print("   minimiser:", best[1], "fours:", best[2])
        assert best is None or best[0][0] >= need
    # Exceptional pair U with repeated U-slice, three repeat triples outside
    # the star of U and no omitted four: S >= L-8 + g, need g >= 4.
    U = frozenset({0, 1})
    vals = [gain(R, ())[0] for R in repeat_sets(3, set()) if all(not U <= x for x in R)]
    print(f"exceptional pair, o=3, a=0: {len(vals)} configurations; min g = {min(vals)}; need >= 4")
    assert min(vals) >= 4
    print("ALL BUDGET-EIGHT FINITE CHECKS PASSED")


if __name__ == "__main__":
    main()
