"""Compare the defining recurrence, the six formulas and the archived OEIS prefix."""

PREFIX = [
    1,3,6,1,6,0,3,11,20,5,16,2,5,19,34,9,26,4,7,27,48,13,36,6,9,35,62,17,
    46,8,11,43,76,21,56,10,13,51,90,25,66,12,15,59,104,29,76,14,17,67,
    118,33,86,16,19,75,132,37,96,18,21,83,146,41,106,20,23,91,160,45,
]


def formula(n):
    k, r = divmod(n - 6, 6)
    return (2*k, 2*k+3, 8*k+11, 14*k+20, 4*k+5, 10*k+16)[r]


def verify(limit):
    value = 1
    for n in range(1, limit + 1):
        if n > 1:
            value = value + n if value % 2 else abs(value - n) // 2
        if n <= len(PREFIX) and value != PREFIX[n-1]:
            raise ValueError(("OEIS prefix", n, value))
        if n >= 6 and value != formula(n):
            raise ValueError(("formula", n, value))
    print(f"Matched all {len(PREFIX)} archived prefix terms and the six formulas through {limit}.")


def verify_meeting_times():
    for n in range(12, 151):
        target = formula(n)
        previous = formula(n - 1)
        # The high even preimage is the largest possible predecessor.
        candidates = [p for p in range(n + 2*target + 2) if p != previous
                      and (p+n if p % 2 else abs(p-n)//2) == target]
        if bool(candidates) != (n % 6 != 4):
            raise ValueError(("preimages", n, candidates))
        for value in candidates:
            for i in range(n-1, 1, -1):
                value = i + 2*value + i % 2
            if value <= 1:
                raise ValueError(("seed", n, value))
            canonical = 1
            for i in range(2, n+1):
                value = value+i if value % 2 else abs(value-i)//2
                canonical = canonical+i if canonical % 2 else abs(canonical-i)//2
                if (value == canonical) != (i == n):
                    raise ValueError(("first meeting", n, i))
    print("Verified all first-meeting classifications from index 12 through 150.")


if __name__ == "__main__":
    verify(1_000_000)
    verify_meeting_times()
