"""Find first unreachable amounts by exact addition of decimal repdigits."""


def main():
    limit = 3_400_000
    coins = []
    repunit = 1
    while repunit <= limit:
        coins.extend(d * repunit for d in range(1, 10) if d * repunit <= limit)
        repunit = 10 * repunit + 1

    mask = (1 << (limit + 1)) - 1
    reachable = 1  # Bit zero represents the empty sum.
    for n in range(1, 9):
        missing = mask ^ reachable
        first = (missing & -missing).bit_length() - 1
        following = reachable
        for coin in coins:
            following |= reachable << coin
        reachable = following & mask
        if first < 1 or not (reachable >> first) & 1:
            raise ValueError(f"unverified threshold at n={n}")
        expected = (1, 10, 21, 320)[n - 1] if n < 5 else (10 ** (n - 1) - 3 * n - 3328) // 3
        if first != expected:
            raise ValueError((n, first, expected))
        print(f"a({n}) = {first}")


if __name__ == "__main__":
    main()
