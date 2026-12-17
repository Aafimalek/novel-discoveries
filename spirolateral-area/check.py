"""Independent vertical scan using horizontal edges. Python 3.10+, no dependencies."""
from collections import defaultdict


def trace(k):
    x = y = turn = 0
    cuts = defaultdict(list)
    # A northward ray crosses a westward segment with positive sign.
    while True:
        dx, dy = ((1, 0), (0, 1), (-1, 0), (0, -1))[turn % 4]
        length = 1 + turn % k
        a, b = x + dx * length, y + dy * length
        for col in range(min(x, a), max(x, a)):
            cuts[col].append((y, -dx))
        x, y = a, b
        turn += 1
        if (x, y, turn % k, turn % 4) == (0, 0, 0, 0):
            break
        if turn >= 4 * k:
            raise AssertionError(("failed to close", k))
    area = 0
    for events in cuts.values():
        total = 0
        last = max(events)[0]
        for height, sign in sorted(events, reverse=True):
            if total:
                area += last - height
            total += sign
            last = height
        if total:
            raise AssertionError(("unbalanced column", k))
    return area


def main():
    areas = [0]
    numerator = [0, 1, 2, 8, 54, 34, 72, 41, 20, 16]
    for k in range(1, 321):
        if k % 4 == 0:
            continue
        n = len(areas)
        value = trace(k)
        num, den = ((16*n*n - 56*n + 48, 3),
                    (16*n*n - 24*n + 11, 3),
                    (28*n*n - 82*n + 70, 9))[n % 3]
        if value * den != num:
            raise AssertionError((k, value, num, den))
        areas.append(value)
        diff = sum(c * areas[n-j] for j, c in ((0, 1), (3, -3), (6, 3), (9, -1))
                   if n >= j)
        if diff != (numerator[n] if n < 10 else 0):
            raise AssertionError((n, diff))
    print(f"Northward ray scan verified {len(areas)-1} areas and coefficients.")
    print("Orders 9, 10, 11:", *areas[7:10])


if __name__ == "__main__":
    main()
