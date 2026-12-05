"""Replay the OEIS table and test the exact restart construction with integers."""
from hashlib import sha256

TABLE_SHA256 = "353fb2dffab4e68576830e8bbeaa1c29d6d18ea9e46efd5392facbbcdef3f144"


def advance(index, value):
    total = value + index + 1
    quotient, remainder = divmod(total, 2)
    return total if remainder else quotient


def check_table():
    table = sha256()
    value = 1
    first_crossing = None
    for n in range(1, 10_001):
        table.update(f"{n} {value}\n".encode("ascii"))
        if value < n or (n >= 9 and 3 * value + 27 > 11 * n):
            raise ValueError((n, value))
        if first_crossing is None and 50 * value > 183 * n:
            first_crossing = (n, value)
        value = advance(n, value)
    if table.hexdigest() != TABLE_SHA256 or first_crossing != (2426, 8883):
        raise ValueError((table.hexdigest(), first_crossing))
    print("Matched all 10000 OEIS terms. First ratio above 3.66: 8883/2426.")


def check_restarts():
    for h in range(101):
        start = (28 + 2 * 4**h) // 3
        value = start + 2
        end = start + 4 * h + 2
        for index in range(start, end):
            value = advance(index, value)
        if 3 * value + 27 != 11 * end:
            raise ValueError((h, start, end, value))
    print("Verified the exact restart identity for h = 0 through 100.")


if __name__ == "__main__":
    check_table()
    check_restarts()
