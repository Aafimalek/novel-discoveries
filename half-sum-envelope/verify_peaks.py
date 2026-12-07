"""Exact replay of the original orbit through 100 million, with integer comparisons."""


def scan(limit):
    value = 1
    recent = 0
    streak = [0] * 4
    longest = 0
    best_n, best_value = 9, 15
    best_gap = 11 * best_n - 3 * best_value
    for n in range(2, limit + 1):
        total = value + n
        retained = total & 1
        value = total if retained else total // 2
        if n == 93_837_822:
            defect = 33*n - 9*value - 77
            if defect != 28 * 4**13:
                raise ValueError(("starting defect", n, value, defect))
        recent = ((recent << 1) | retained) & 15
        phase = n % 4
        streak[phase] = streak[phase] + 1 if n >= 5 and recent == 3 else 0
        if streak[phase] > longest:
            longest = streak[phase]
            print(f"First {longest} blocks end at n={n}, a(n)={value}")
        if n >= 9:
            gap = 11 * n - 3 * value
            if gap * best_n < best_gap * n:
                best_n, best_value, best_gap = n, value, gap
    return best_n, best_value, best_gap, longest


if __name__ == "__main__":
    result = scan(100_000_000)
    if result != (93_837_874, 344_072_193, 35, 13):
        raise ValueError(result)
    print("Closest ratio for 9 <= n <= 100,000,000 and maximum block length verified.")
