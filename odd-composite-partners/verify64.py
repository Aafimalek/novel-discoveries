"""Find the first common power for the odd composites up to 64 by trial division."""
from math import isqrt


def least_factor(n):
    """Return the least prime factor of n, for n >= 2."""
    if n < 2:
        raise ValueError(n)
    for divisor in range(2, isqrt(n) + 1):
        if n % divisor == 0:
            return divisor
    return n


def main():
    shifts = [n for n in range(3, 65, 2) if least_factor(n) < n]
    for exponent in range(32):
        power = 2**exponent
        certificates = []
        for c in shifts:
            d = power - c
            if d <= 1 or d == c or d % 2 == 0:
                print(f"e={exponent}: c={c}, inadmissible complement {d}")
                break
            p = least_factor(d)
            if p == d:
                print(f"e={exponent}: c={c}, prime complement {d}")
                break
            certificates.append((c, d, p))
        else:
            if exponent != 31 or len(certificates) != 14:
                raise ValueError((exponent, certificates))
            for c, d, p in certificates:
                print(f"{power} = {c} + {p} * {d // p}")
            print("Verified: 14 odd composites, least common exponent 31.")
            return
    raise ValueError("No common exponent through 31")


if __name__ == "__main__":
    main()
