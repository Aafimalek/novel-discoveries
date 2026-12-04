"""Construct optimal distinct probes on a square rook board (n >= 3)."""

import argparse


def optimal_size(n, k=4):
    if n < 3 or not 1 <= k <= 2 * n:
        raise ValueError("requires n >= 3 and 1 <= k <= 2n")
    if k == 1:
        return (4 * n - 2) // 3
    if k == 2:
        return (4 * n + 2) // 3
    if k == 3:
        return 2 * n
    if k == 4:
        return (24 * n + 10) // 11 + (n == 5)
    return ((k + 1) // 2) * n - k % 2


def kernel_paths(n):
    """Yield ((side, vertex), (side, vertex), length) before subdivision."""
    if n in (3, 4):
        for length in (2 * n - 5, 3, 3):
            yield (0, 0), (1, 0), length
        return
    if n in (5, 6, 7):
        # Two parallel diagonals per index and one copy of each off-diagonal.
        pairs = [(0, 1), (1, 0), (0, 0), (1, 1), (0, 0), (1, 1)]
        for index, (row, col) in enumerate(pairs):
            yield (0, row), (1, col), 1 if index < 8 - n else 3
        return

    s = (2 * n + 10) // 11
    x = 11 * s - 2 * n
    unused = []
    for i in range(s):
        cross = x // s + (i < x % s)
        for _ in range(cross):
            yield (0, i), (1, i), 3
        unused.extend([i] * (3 - cross))
    half = len(unused) // 2
    for side in (0, 1):
        for a, b in zip(unused[:half], unused[half:], strict=True):
            yield (side, a), (side, b), 4


def four_probes(n):
    paths = list(kernel_paths(n))
    next_index = [0, 0]
    for a, b, _ in paths:
        for part, vertex in (a, b):
            next_index[part] = max(next_index[part], vertex + 1)
    cells = []
    for start, end, length in paths:
        side, v = start
        for step in range(1, length + 1):
            other = 1 - side
            if step == length:
                assert end[0] == other
                w = end[1]
            else:
                w = next_index[other]
                next_index[other] += 1
            cells.append((v, w) if side == 0 else (w, v))
            side, v = other, w
    assert next_index == [n, n]
    return cells


def star_forest(n):
    side = 3 + n % 3
    blocks = [side] + [3] * ((n - side) // 3)
    cells = []
    offset = 0
    for size in blocks:
        if size == 5:
            cells.extend((offset + j // 2, offset + j) for j in range(4))
            cells.extend((offset + i, offset + 4) for i in range(2, 5))
        else:
            for j in range(1, size):
                cells.extend([(offset, offset + j), (offset + j, offset)])
        offset += size
    return cells


def probes(n, k=4):
    """Return a sorted, zero-based list of (row, column) probes."""
    optimal_size(n, k)
    if k == 1:
        if n == 3:
            return [(0, 0), (1, 0), (2, 1)]
        return sorted(star_forest(n - 1))
    if k == 2:
        return sorted(star_forest(n))
    if k == 4:
        return sorted(four_probes(n))
    width = (k + 1) // 2
    cells = [(i, (i + j) % n) for i in range(n) for j in range(width)]
    if k >= 5 and k % 2:
        cells.remove((0, 0))
    return sorted(cells)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("-k", type=int, default=4, help="required disagreements")
    args = parser.parse_args()
    for row, column in probes(args.n, args.k):
        print(row, column)
