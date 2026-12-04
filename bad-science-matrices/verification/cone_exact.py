"""Independent exact certificate for the sharp one-row inequality in eight dimensions.

Use signed permutations to write the row as a nonnegative combination of
the eight initial-segment rays. For an integer ray a define H(a) as the
maximum of the sum of the m largest cube scores divided by L(m), including
zero. Then sum_{x in S} a.x <= L(|S|) H(a) for all S. For nonnegative
coefficients c_i, if a_i.a_j >= H(a_i) H(a_j) for every i,j, expansion of
the square gives ||sum c_i a_i|| >= sum c_i H(a_i). This proves the bound
on that cone. Subdividing by an interior ray of a two-dimensional face
covers the parent: subtract the greatest multiple of that new ray possible
from the two affected coefficients, leaving at least one coefficient zero.

Floating point only selects which failing edge to split and the relative
integer multipliers. Every leaf, including both contacts, uses exact
arithmetic in Z[sqrt(3)]. No data or intermediate values from the PR used.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, sqrt


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def nonnegative(a, b):
    if b >= 0:
        return a >= 0 or a*a <= 3*b*b
    return a >= 0 and a*a >= 3*b*b


def line(m):
    return 64 - 2*m, 2*m - 32


@lru_cache(None)
def support(ray):
    scores = [0]
    for z in ray:
        scores = [v + z for v in scores] + [v - z for v in scores]
    # L(m)>0 and is increasing. A nonpositive next score cannot improve
    # the ratio once the positive initial segment has been exhausted.
    best, a, b = 0, *line(0)
    total = 0
    for m, score in enumerate(sorted(scores, reverse=True), 1):
        if score <= 0:
            break
        total += score
        c, d = line(m)
        if nonnegative(total*a - best*c, total*b - best*d):
            best, a, b = total, c, d
    return best, a, b


@lru_cache(None)
def gram(a, b):
    u, p, q = support(a)
    v, r, s = support(b)
    g = dot(a,b)
    if nonnegative(g*(p*r+3*q*s)-u*v, g*(p*s+q*r)):
        return None
    return g * (p+q*sqrt(3)) * (r+s*sqrt(3)) / (u*v)


def split(a, b):
    ratio = sqrt(dot(a, a) / dot(b, b))
    c = round(1/ratio) if 1/ratio > 1.5 else 1
    d = round(ratio) if ratio > 1.5 else 1
    mid = tuple(c*x+d*y for x, y in zip(a,b))
    common = gcd(*mid)
    return tuple(x//common for x in mid)


def main():
    root = tuple(tuple(int(j <= i) for j in range(8)) for i in range(8))
    stack = [(root, 0)]
    nodes = leaves = depth = 0
    while stack:
        rays, level = stack.pop()
        nodes += 1
        depth = max(depth, level)
        failures = []
        for i,j in combinations_with_replacement(range(8),2):
            value = gram(rays[i],rays[j])
            if value is not None:
                if i == j:
                    raise ValueError(("ray violates theorem",rays[i]))
                failures.append((value,i,j))
        if not failures:
            leaves += 1
            continue
        _,i,j = min(failures)
        mid = split(rays[i],rays[j])
        for index in (i,j):
            child = list(rays)
            child[index] = mid
            stack.append((tuple(child),level+1))
    print(f"PASS: {nodes} cones, {leaves} certified leaves, "
          f"{support.cache_info().currsize} distinct rays, maximum depth {depth}")


if __name__ == "__main__":
    main()
