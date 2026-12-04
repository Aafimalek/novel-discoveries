"""Deterministic checks using only the replies returned by the probes."""

from itertools import combinations, combinations_with_replacement, product

from construct import optimal_size, probes


def reply(secret, probe):
    return int(secret[0] == probe[0]) + int(secret[1] == probe[1])


def transcript(n, cells):
    # Two bit planes encode symbols 0, 1, 2. A bit in their XOR union
    # counts one changed reply even for a change of magnitude two.
    words = []
    for secret in product(range(n), repeat=2):
        planes = [0, 0, 0]
        for i, probe in enumerate(cells):
            planes[reply(secret, probe)] |= 1 << i
        words.append((planes[1], planes[2]))
    return words


def minimum_distance(n, cells):
    return min(((a ^ c) | (b ^ d)).bit_count()
               for (a, b), (c, d) in combinations(transcript(n, cells), 2))


def witness_masks(n):
    cells = list(product(range(n), repeat=2))
    masks = set()
    for a, b in combinations(cells, 2):
        masks.add(sum(1 << i for i, p in enumerate(cells)
                      if reply(a, p) != reply(b, p)))
    return sorted(masks, key=lambda m: (m.bit_count(), m))


def check_smaller_boards(n):
    # All probe subsets of size optimum - 1 up to permuting rows.
    # Sorting the row masks gives exactly one representative per orbit.
    witnesses = witness_masks(n)
    size = optimal_size(n) - 1
    checked = 0
    for rows in combinations_with_replacement(range(1 << n), n):
        if sum(row.bit_count() for row in rows) != size:
            continue
        selected = sum(row << (r * n) for r, row in enumerate(rows))
        if all((selected & w).bit_count() >= 4 for w in witnesses):
            raise AssertionError((n, rows, "smaller solution"))
        checked += 1
    print(f"n={n}: ruled out {checked} row orbits of size {size}")


def check_exact_profile(n):
    witnesses = witness_masks(n)
    best = [n * n + 1] * (2 * n + 1)
    for rows in combinations_with_replacement(range(1 << n), n):
        selected = sum(row << (r * n) for r, row in enumerate(rows))
        distance = min((selected & w).bit_count() for w in witnesses)
        for k in range(1, distance + 1):
            best[k] = min(best[k], selected.bit_count())
    assert best[1:] == [optimal_size(n, k) for k in range(1, 2 * n + 1)]
    print(f"n={n}: exhaustive optimal sizes {best[1:]}")


def main():
    for n in (3, 4):
        check_exact_profile(n)
    for n in (3, 4, 5):
        check_smaller_boards(n)
    for n in range(3, 34):
        cells = probes(n)
        assert len(set(cells)) == len(cells) == optimal_size(n)
        assert all(0 <= r < n and 0 <= c < n for r, c in cells)
        distance = minimum_distance(n, cells)
        assert distance >= 4, (n, distance)
        print(f"n={n}: {len(cells)} probes, minimum reply distance {distance}")
    cases = 0
    for n in range(3, 13):
        for k in range(1, 2 * n + 1):
            cells = probes(n, k)
            assert len(set(cells)) == len(cells) == optimal_size(n, k)
            assert all(0 <= r < n and 0 <= c < n for r, c in cells)
            assert minimum_distance(n, cells) >= k, (n, k)
            cases += 1
    print(f"All {cases} feasible (n, k) constructions passed for 3 <= n <= 12")
    print("PASS")


if __name__ == "__main__":
    main()
