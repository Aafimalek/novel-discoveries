"""Rebuild the shifted square from its digits, independently of the residue proof."""

from math import isqrt


def check(k):
    q = 47 ** (2 * k + 1)
    x, rem = divmod(21 * q + 25, 92)
    if rem:
        raise ValueError(f"nonintegral first root at k={k}")
    remaining = x * x
    shifted = length = 0
    place = 1
    while remaining:
        remaining, digit = divmod(remaining, 47)
        if digit == 46:
            raise ValueError(f"carry at k={k}, position {length}")
        shifted += (digit + 1) * place
        length += 1
        place *= 47
    y = isqrt(shifted)
    if length != 4 * k + 2 or y * y != shifted or 92 * y != 25 * q + 21:
        raise ValueError(f"failed shift at k={k}")
    return length


if __name__ == "__main__":
    lengths = [check(k) for k in range(251)]
    print(f"Verified {len(lengths)} pairs, from {lengths[0]} to {lengths[-1]} digits in steps of four.")
