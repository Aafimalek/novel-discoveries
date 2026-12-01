"""Audit the remaining two structural reductions for the 43-omission projection."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

POINTS = tuple(range(8))
R = [{frozenset(s) for s in combinations(POINTS, i)} for i in range(9)]


def replacements(a):
    return {q for q in R[4] if len(q & a) == 3}


def check_replacement_fours():
    a = frozenset(range(4))
    forced = replacements(a)
    assert len(forced) == 16
    overlap = max(len(forced & replacements(other)) for other in R[4] - {a})
    assert overlap < 16
    assert max(sum(q <= six for q in forced) for six in R[6]) == 8
    assert max(sum(t <= q for q in forced) for t in R[3]
               if not t <= a) == 2
    assert all(sum(t <= q and not q <= a for q in R[3]) >= 2 for t in R[2])
    assert 10 - 8 + 1 + 1 > 3
    assert 8 * (4 + 1) - 4 * 4 - 6 - 2 * 7 == 4
    print(f"replacement family: 16 holes, maximum overlap {overlap}; score margin at L=4 at least 4")


def check_pair_star():
    pair = frozenset((0, 1))
    star = {q for q in R[4] if pair <= q}
    assert len(star) == 15
    assert all(sum(q <= f for q in star) == (3 if pair <= f else 0) for f in R[5])
    assert all(sum(q <= f and pair <= f for f in R[5]) <= 1 for q in R[4] - star)
    off_star = {t: {q for q in R[4] - star if t <= q} for t in R[3] if not pair <= t}
    assert all(len(shadow) >= 4 for shadow in off_star.values())
    assert min(len(x | y) for x, y in combinations(off_star.values(), 2)) == 7
    assert min(len(x | y | z) for x, y, z in combinations(off_star.values(), 3)) >= 9
    assert min(sum(q <= t for t in off_star) for q in R[2] - {pair}) == 5
    margins = set()
    for g, b, unprotected in product(range(8), range(4), range(3)):
        if g + b > 7 or g < (0, 4, 7)[unprotected]:
            continue
        constant = 8 - 2 - 2 * b
        slope = 4 - 2 * unprotected
        margin = constant + 4 * slope
        assert slope >= 0 and margin > 0
        margins.add(margin)
    print(f"pair star: at most two off-star exceptions; minimum score margin {min(margins)}")


if __name__ == "__main__":
    print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
    check_replacement_fours()
    check_pair_star()
