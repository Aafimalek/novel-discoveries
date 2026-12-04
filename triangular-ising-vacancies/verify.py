"""Check spin witnesses, local lower bounds, and independent transfer minima."""
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

STEPS = [(1, 0), (0, 1), (-1, 1)]


def check_all(L):
    sites = [(x, y) for x in range(L) for y in range(L)]
    n = len(sites)

    def move(site, dx, dy):
        x, y = site
        return (x + dx) % L, (y + dy) % L

    edges = [(p, move(p, dx, dy)) for p in sites for dx, dy in STEPS]
    neighbors = {p: set() for p in sites}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    color = {p: (p[0] - p[1]) % 3 for p in sites}
    masks = {p: 1 << i for i, p in enumerate(sites)}
    sub = [sum(masks[p] for p in sites if color[p] == c) for c in range(3)]
    grid = (1 << n) - 1
    first = sum(1 << (x * L) for x in range(L))

    def shift(bits, dx, dy):
        # Row-major storage has y varying fastest. STEPS only uses dy=0 or 1.
        if dy:
            bits = ((bits & ~first) >> 1) | ((bits & first) << (L - 1))
        d = (dx * L) % n
        return ((bits >> d) | (bits << (n - d))) & grid

    def energy(up, occupied):
        ans = 0
        for dx, dy in STEPS:
            live = occupied & shift(occupied, dx, dy)
            ans += live.bit_count() - 2 * (live & (up ^ shift(up, dx, dy))).bit_count()
        return ans

    motifs = set()
    for p in sites:
        for sign in (-1, 1):
            motifs.add(frozenset([p, move(p, 2 * sign, 0), move(p, 0, 2 * sign)]))
    assert len(motifs) == 2 * n
    counts = Counter()
    energy_sums = []
    for size in range(4):
        rooted = [()] if size == 0 else (
            (sites[0],) + rest for rest in combinations(sites[1:], size - 1))
        tally = 0
        rooted_energy = 0
        for holes in rooted:
            deleted = set(holes)
            m = sum(v in neighbors[u] for u, v in combinations(holes, 2))
            exception = frozenset(holes) in motifs
            predicted = -n + m + 2 * exception
            occupied = grid ^ sum(masks[p] for p in holes)
            energies = []
            # Freeze two colors opposite and minimize each spin on the third.
            for free in range(3):
                positive = (free + 1) % 3
                up = sub[positive]
                affected = set().union(*(neighbors[p] for p in holes))
                for p in affected - deleted:
                    if color[p] == free:
                        field = sum(1 if color[q] == positive else -1
                                    for q in neighbors[p] - deleted)
                        if field < 0:
                            up |= masks[p]
                energies.append(energy(up, occupied))
            attained = min(energies)
            assert attained == predicted, (L, holes, energies, predicted)
            rooted_energy += attained
            if exception:
                # Each side of this occupied central triangle is forced
                # antiferromagnetic by an adjacent one-vacancy face.
                centers = [neighbors[u] & neighbors[v] for u, v in combinations(holes, 2)]
                assert all(len(s) == 1 for s in centers)
                middle = [next(iter(s)) for s in centers]
                assert all(v in neighbors[u] for u, v in combinations(middle, 2))
            tally += 1
            counts[size, exception] += 1
        assert tally == (comb(n - 1, size - 1) if size else 1)
        energy_sums.append(rooted_energy * n // size if size else rooted_energy)
    total = sum(counts[3, v] for v in (True, False)) * n // 3
    exceptional = counts[3, True] * n // 3
    assert total == comb(n, 3) and exceptional == 2 * n
    print(f"{L}x{L}: all {total} triples verified up to translation, {exceptional} exceptions")
    # Expand the exact binomial weights p^k (1-p)^(N-k) through degree three.
    coefficients = [
        sum((-1)**(j-k) * comb(n-k, j-k) * energy_sums[k] for k in range(j+1))
        for j in range(4)]
    assert coefficients == [-n, 0, 3*n, 4*n]
    print("Verified finite-volume energy coefficients per site: -1, 0, 3, 4")


def transfer(L, holes):
    """Minimize the full Hamiltonian over unrestricted row configurations."""
    rows = []
    horizontal = []
    for y in range(L):
        columns = [x for x in range(L) if (x, y) not in holes]
        states = np.zeros((2**len(columns), L), dtype=np.int16)
        for i, x in enumerate(columns):
            states[:, x] = 2 * ((np.arange(len(states)) >> i) & 1) - 1
        rows.append(states)
        horizontal.append((states * np.roll(states, -1, axis=1)).sum(axis=1, dtype=np.int16))
    steps = []
    for y, row in enumerate(rows):
        following = rows[(y + 1) % L]
        inter = row @ (following + np.roll(following, 1, axis=1)).T
        steps.append(inter + horizontal[y][:, None])
    best = 1000
    # Simultaneous global reversal permits fixing one occupied spin in row 0.
    for start in range(0, len(rows[0]), 2):
        partial = steps[0][start]
        for step in steps[1:-1]:
            partial = (partial[:, None] + step).min(axis=0)
        best = min(best, int((partial + steps[-1][:, start]).min()))
    return best


if __name__ == "__main__":
    for length in (9, 12):
        check_all(length)
    examples = [
        ([(0, 0), (2, 0), (0, 2)], -79),
        ([(0, 0), (2, 0), (0, 3)], -81),
        ([(0, 0), (1, 0), (0, 1)], -78),
        ([(0, 0), (1, 0), (2, 0)], -79),
        ([(0, 0), (1, 0), (4, 4)], -80),
    ]
    for holes, expected in examples:
        measured = transfer(9, holes)
        assert measured == expected, (holes, measured, expected)
        print(f"Unrestricted 9x9 transfer minimum {measured} for {holes}")
