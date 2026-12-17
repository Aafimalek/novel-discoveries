"""Independent finite replay from ordinary set membership. No Lean queue."""


def replay(limit=1_000_000):
    value = 3
    seen = {value}
    best = live = root = 0
    start, k, r = 94, 11, 0
    rows = merges = 0
    for n in range(1, limit + 1):
        delta = value - n
        idx = n + 1
        if (idx if idx - 5 in seen else idx - 2) in seen:
            live += 1
            best = max(best, live)
            value += 1
        else:
            live = 0
            value += 2
        seen.add(value)
        if n < 94:
            continue
        while (root + 1)**3 <= 12*n:
            root += 1
        assert root**2 <= 4*delta + 52*root + 4
        assert 4*delta <= (root + 17)**2
        assert root - 18 <= best <= root + 15
        if n == start:
            rows += 1
            lengths = [k, *range(r + 10, 9, -2)]
            if r % 2:
                lengths.append(5)
            lengths.extend([4, 3])
            assert live == 0
            assert value == n + sum(lengths)
            missing = [x for x in range(n - 3, value) if x not in seen]
            assert missing[0] == n - 1 and missing[-1] == value - 1
            assert [y - x for x, y in zip(missing, missing[1:])] == lengths
            start += sum(lengths)
            if k == 5:
                k, r = r + 14, r - 1
                merges += 1
            else:
                k, r = k - 1, r + 1
        if n in (94, 1000, 10000, 100000, limit):
            print(f"n={n} excess={delta} longest={best} floor_cuberoot={root}")
    print(f"Checked {rows} row starts including {merges} merges.")


if __name__ == "__main__":
    replay()
