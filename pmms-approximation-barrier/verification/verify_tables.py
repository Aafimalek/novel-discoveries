#!/usr/bin/env python3
"""Checker 2 (independent algorithm, exact integer arithmetic).

Same quantity as verify_naive.py, computed differently: bundles are bitmasks, each agent's
two-agent maximin share is tabulated once for all 2^m subsets as the largest subset sum not
exceeding half the subset's value, and ratios are compared by integer cross-multiplication.
It also writes, for every allocation, one witness (i, j, T) with

    v_i(X_i) * 1239 <= 1223 * min(v_i(T), v_i((X_i u X_j) \\ T)),

and checks every witness again from scratch, so the bound alpha* <= 1223/1239 is confirmed
by a third, purely local test per allocation.

Usage: python3 verify_tables.py instance.txt [witness_out.csv]
"""
import sys
from fractions import Fraction


def read_instance(path):
    return [list(map(int, line.split())) for line in open(path) if line.strip()]


def tables(vals, m):
    full = 1 << m
    s = [0] * full
    for S in range(1, full):
        low = (S & -S).bit_length() - 1
        s[S] = s[S & (S - 1)] + vals[low]
    mu, arg = [0] * full, [0] * full
    for S in range(full):
        half, best, bt = s[S] // 2, -1, 0
        T = S
        while True:
            if half >= s[T] > best:
                best, bt = s[T], T
            if T == 0:
                break
            T = (T - 1) & S
        mu[S], arg[S] = best, bt   # best = largest subset sum <= s[S]/2 = two-agent MMS
    return s, mu, arg


def main():
    values = read_instance(sys.argv[1])
    out = sys.argv[2] if len(sys.argv) > 2 else None
    n, m = len(values), len(values[0])
    full = 1 << m
    tab = [tables(values[i], m) for i in range(n)]
    P, Q = 1223, 1239
    best = None
    witnesses = []
    count = 0
    # enumerate allocations as base-n digit strings
    for code in range(n ** m):
        x, masks = code, [0] * n
        for g in range(m):
            masks[x % n] |= 1 << g
            x //= n
        count += 1
        worst, wit = None, None
        for i in range(n):
            s, mu, arg = tab[i]
            own = s[masks[i]]
            for j in range(n):
                if j == i:
                    continue
                S = masks[i] | masks[j]
                if mu[S] == 0:
                    continue
                # compare own/mu[S] with worst = (a, b)
                if worst is None or own * worst[1] < worst[0] * mu[S]:
                    worst, wit = (own, mu[S]), (i, j, arg[S], S)
        r = Fraction(*worst)
        if best is None or r > best:
            best = r
        witnesses.append((code,) + wit)
    # independent re-check of each witness against the claimed bound
    ok = True
    for code, i, j, T, S in witnesses:
        x, masks = code, [0] * n
        for g in range(m):
            masks[x % n] |= 1 << g
            x //= n
        assert S == masks[i] | masks[j] and (T & ~S) == 0
        vi = values[i]
        own = sum(vi[g] for g in range(m) if masks[i] >> g & 1)
        a = sum(vi[g] for g in range(m) if T >> g & 1)
        b = sum(vi[g] for g in range(m) if (S & ~T) >> g & 1)
        if not (own * Q <= P * min(a, b)):
            ok = False
            print("witness fails for allocation code", code)
            break
    if out:
        with open(out, "w") as f:
            f.write("allocation_code,i,j,T_mask,pool_mask\n")
            for w in witnesses:
                f.write(",".join(map(str, w)) + "\n")
    print(f"agents={n} goods={m} allocations checked={count}")
    print(f"max over allocations of min pairwise ratio = {best} (= {float(best):.9f})")
    print(f"every allocation has a witness certifying ratio <= {P}/{Q}: {ok}")
    print(f"best < 78/79: {best < Fraction(78, 79)}")


if __name__ == "__main__":
    main()
