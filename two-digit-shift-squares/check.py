"""Independent exhaustive check from positional digits for bases 2 through 1000."""
from math import isqrt


def admits(base):
    for root in range(isqrt(base - 1) + 1, base):
        high, low = divmod(root * root, base)
        if max(high, low) + 1 >= base:
            continue
        shifted = (high + 1) * base + low + 1
        if isqrt(shifted) ** 2 == shifted:
            return True
    return False


for b in range(2, 1001):
    predicted = (b >= 4 and b % 2 == 0) or (b >= 23 and b % 4 == 3)
    if admits(b) != predicted:
        raise ValueError(b)
print("Verified the classification independently for all 999 bases from 2 through 1000.")
