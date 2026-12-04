"""Classify labelled probe placements by their surviving distance signatures.

Standalone Python 3, standard library. Each bit in the packed table is one
whole placement. Board cells are numbered in row-major order starting at zero.
"""

from collections import Counter, deque
from itertools import combinations
from math import comb


def all_distances(n, *, direct=False):
    """Shortest paths in the Cartesian or direct square of a clique."""
    cells = range(n * n)
    neighbors = [[] for _ in cells]
    for i, j in combinations(cells, 2):
        share_line = i // n == j // n or i % n == j % n
        if share_line != direct:
            neighbors[i].append(j)
            neighbors[j].append(i)
    distances = []
    for start in cells:
        row = [-1] * len(cells)
        row[start] = 0
        queue = deque([start])
        while queue:
            vertex = queue.popleft()
            for neighbor in neighbors[vertex]:
                if row[neighbor] == -1:
                    row[neighbor] = row[vertex] + 1
                    queue.append(neighbor)
        distances.append(row)
    return distances


def failing_placements(distances, *, weak=False):
    dimension = len(distances)
    count = 1 << dimension
    seeds = bytearray(count // 8)
    for u, v in combinations(distances, 2):
        equal = 0
        unit = []
        double = []
        for i, (a, b) in enumerate(zip(u, v, strict=True)):
            if a == b:
                equal |= 1 << i
            elif weak and abs(a - b) == 2:
                double.append(1 << i)
            else:
                unit.append(1 << i)
        # Total gap at most three: up to three unit gaps, or one double
        # and up to one unit. Subsets will be filled in below.
        maxima = [equal | sum(group) for group in combinations(unit, min(3, len(unit)))]
        for heavy in double:
            maxima.extend(equal | heavy | light for light in (unit or [0]))
        for placement in maxima:
            seeds[placement // 8] |= 1 << (placement % 8)

    # Close downward. For every failing placement containing cell i, mark
    # the placement obtained by deleting i. These operations commute.
    bad = int.from_bytes(seeds, "little")
    for i in range(dimension):
        step = 1 << i
        if step < 8:
            pattern = bytes([{1: 0x55, 2: 0x33, 4: 0x0F}[step]])
        else:
            pattern = b"\xff" * (step // 8) + bytes(step // 8)
        # This mask selects precisely the table indices with cell i absent.
        absent = int.from_bytes(pattern * (len(seeds) // len(pattern)), "little")
        bad |= (bad >> step) & absent
    return bad.to_bytes(len(seeds), "little")


def survives_every_erasure(placement, distances):
    """Literal decoding, using just the distances after dropping three probes."""
    kept_size = max(0, len(placement) - 3)
    for kept in combinations(placement, kept_size):
        signatures = {tuple(row[i] for i in kept) for row in distances}
        if len(signatures) != len(distances):
            return False
    return True


def audit():
    small = all_distances(3)
    packed = failing_placements(small)
    for mask in range(1 << 9):
        probes = [i for i in range(9) if mask & (1 << i)]
        failed = bool(packed[mask // 8] & (1 << (mask % 8)))
        assert failed == (not survives_every_erasure(probes, small))
    print("3x3: all 512 packed decisions matched literal erasure decoding")

    small_weak = failing_placements(all_distances(3, direct=True), weak=True)
    def least_size(table):
        return min(m.bit_count() for m in range(1 << 9)
                   if not (table[m // 8] & (1 << (m % 8))))
    assert least_size(packed) == 7 and least_size(small_weak) == 6
    print("3x3: ordinary rook optimum 7, weak direct-product optimum 6")
    assert failing_placements(all_distances(4)) == failing_placements(
        all_distances(4, direct=True), weak=True)
    print("4x4: ordinary and weak-direct decisions agree on all 65536 placements")
    distances = all_distances(5)
    packed = failing_placements(distances)
    assert packed == failing_placements(all_distances(5, direct=True), weak=True)
    print("5x5: ordinary and weak-direct decisions agree on all 33554432 placements")
    valid = Counter()
    # Each byte describes eight placements with identical high 22 bits.
    # Count by number of probes so sizes 11 and 12 can be read separately.
    for high, byte in enumerate(packed):
        if byte == 255:
            continue
        high_size = high.bit_count()
        for low in range(8):
            if not (byte & (1 << low)):
                valid[high_size + low.bit_count()] += 1

    print(f"5x5: classified {8 * len(packed)} labelled placements")
    for size in (11, 12):
        print(f"size {size}: {valid[size]} valid of {comb(25, size)}")
    assert min(valid) == 12
    # This is the displayed five-by-five witness in the PR, read by rows.
    witness = [0, 1, 3, 5, 7, 9, 11, 12, 15, 18, 21, 24]
    assert survives_every_erasure(witness, distances)
    print("12-probe witness: all 220 three-erasure patterns distinguish all 25 cells")
    print("PASS")


if __name__ == "__main__":
    audit()
