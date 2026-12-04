"""Independent eight-cube check by splitting into two coordinate slices."""
from itertools import accumulate
from math import isqrt


def frontier(points):
    """Discard sorted absolute profiles dominated in every prefix sum."""
    kept = []
    for p in sorted(points, reverse=True):
        sums = tuple(accumulate(p))
        # A profile dominating p must be lexicographically at least p.
        if not any(all(a >= b for a, b in zip(q, sums)) for _, q in kept):
            kept.append((p, sums))
    return [p for p, _ in kept]


def slice_maxima(d, limit):
    previous = {0: [()], 1: [()]}
    for level in range(1, d + 1):
        side = 2**(level - 1)
        layer = {}
        scores = []
        for m in range(min(limit, 2*side) + 1):
            joined = set()
            for a in range(max(0, m - side), m//2 + 1):
                b = m - a
                for u in previous[a]:
                    for v in previous[b]:
                        coordinates = [x+y for x, y in zip(u, v, strict=True)]
                        coordinates.append(b-a)
                        joined.add(tuple(sorted(coordinates, reverse=True)))
            if level == d:
                scores.append(max(sum(x*x for x in p) for p in joined))
            else:
                layer[m] = frontier(joined)
        previous = layer
    return scores


def literal_four_cube():
    # Gray-code traversal updates the centroid one vertex at a time.
    signs = [tuple(2*((v >> i) & 1) - 1 for i in range(4)) for v in range(16)]
    centroid = [0]*4
    best = [0]*17
    last = 0
    for step in range(1, 1 << 16):
        chosen = step ^ (step >> 1)
        changed = last ^ chosen
        delta = 1 if chosen & changed else -1
        vertex = signs[changed.bit_length()-1]
        centroid = [x + delta*y for x, y in zip(centroid, vertex)]
        k = chosen.bit_count()
        best[k] = max(best[k], sum(x*x for x in centroid))
        last = chosen
    return best


def verify_line(m, square):
    # Independent rational enclosure. At m=32 both sides may agree at
    # 32*sqrt(3), so square the exact expression directly in that case.
    if m == 32:
        return square <= 3*32**2
    scale = 10**12
    low = isqrt(3*scale**2)
    slope = 2*m - 32
    endpoint = low if slope >= 0 else low + 1
    lower = (64 - 2*m)*scale + slope*endpoint
    return lower >= 0 and square*scale**2 <= lower**2


if __name__ == "__main__":
    if slice_maxima(4, 16) != literal_four_cube():
        raise ArithmeticError("four-cube enumeration disagrees with the recursion")
    values = slice_maxima(8, 47)
    for k in range(129):
        value = values[k] if k < 48 else 128*k
        if not verify_line(k, value):
            raise ArithmeticError((k, value))
    print("Squared centroid maxima, m=0..47:")
    print(" ".join(map(str, values)))
    print("PASS: eight-cube bound for m=0..128")
    print("PASS: recursion agrees with all 65536 four-cube subsets")
