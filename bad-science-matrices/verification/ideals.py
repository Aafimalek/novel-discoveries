"""Exact centroid maxima on the eight-cube by enumeration of order ideals."""
from itertools import product


def centroid_maxima(dimension, cap):
    # A vertex's binary mask lists its negative coordinates, cheapest first.
    size = 1 << dimension
    required = []
    signs = []
    for p in range(size):
        parents = []
        if p & 1:
            parents.append(p - 1)
        for j in range(1, dimension):
            if (p >> (j - 1)) & 3 == 2:
                parents.append(p - (1 << (j - 1)))
        required.append(sum(1 << q for q in parents))
        signs.append(tuple(1 - 2 * ((p >> j) & 1) for j in range(dimension)))

    best = [0] * (cap + 1)

    def visit(first, selected, count, total):
        best[count] = max(best[count], sum(v * v for v in total))
        if count == cap:
            return
        for p in range(first, size):
            if required[p] & ~selected == 0:
                extended = tuple(a + b for a, b in zip(total, signs[p], strict=True))
                visit(p + 1, selected | (1 << p), count + 1, extended)

    visit(0, 0, 0, (0,) * dimension)
    return best


def nonnegative(a, b):
    """Exact sign test for a + b*sqrt(3), including zero."""
    if b == 0:
        return a >= 0
    if b > 0:
        return a >= 0 or 3 * b * b >= a * a
    return a >= 0 and a * a >= 3 * b * b


def check_bound(m, squared_norm):
    # The supporting line is positive. Check its square minus the bound.
    a, b = 64 - 2 * m, 2 * m - 32
    return nonnegative(a, b) and nonnegative(a*a + 3*b*b - squared_norm, 2*a*b)


def check_matrices():
    # Start with four antipodal sign patterns on three coordinates.
    # Splitting a pattern replaces it by both of its four-coordinate children.
    for dimension in range(4, 9):
        for rows in range(4, 9):
            patterns = []
            for index, (a, b) in enumerate(product((-1, 1), repeat=2)):
                if index < rows - 4:
                    patterns.extend([(1, a, b, -1), (1, a, b, 1)])
                else:
                    patterns.append((1, a, b))
            if len(patterns) != rows:
                raise ArithmeticError("wrong row count")
            hits = {3: 0, 4: 0}
            for x in product((-1, 1), repeat=dimension):
                # Twelve times the squared normalized inner product is integral.
                scores = [(12 // len(p)) * sum(v*x[i] for i, v in enumerate(p))**2
                          for p in patterns]
                value = max(scores)
                if value not in (36, 48):
                    raise ArithmeticError((dimension, rows, x, value))
                hits[value // 12] += 1
            block = 1 << (dimension - 2)
            if hits != {3: (8 - rows)*block, 4: (rows - 4)*block}:
                raise ArithmeticError((dimension, rows, hits))


if __name__ == "__main__":
    maxima = centroid_maxima(8, 47)
    for m in range(129):
        upper = maxima[m] if m < len(maxima) else 128*m
        if not check_bound(m, upper):
            raise ArithmeticError((m, upper))
    check_matrices()
    print("Squared centroid maxima, m=0..47:")
    print(" ".join(map(str, maxima)))
    print("PASS: eight-cube bound for m=0..128")
    print("PASS: 25 rectangular witnesses, all signed inputs")
