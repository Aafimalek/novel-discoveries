# Exclusion of the one-source, six-isolate case

A weak ground-minimal height-six Frankl counterexample cannot have exactly
one forcing source and six isolates. This combines written reductions
with an exact finite replay under the hypotheses of the
[one-source setup](../at-most-three-large-omissions/README.md). Other
forcing configurations are outside this case. The proof remains outside Lean.

The [earlier packets](../exactly-eighteen-large-omissions/README.md) exclude
zero through eighteen large omissions. The [nineteenth stratum](../exactly-nineteen-large-omissions/README.md)
is excluded by the same four tests used here. Every source-containing
trace of rank five or six is present by the co-isolate maxima. The only
large omissions are among the 20 triples and 15 four-sets, so the
remaining omission counts are exactly 20 through 35.

The [checker](../exactly-nineteen-large-omissions/replay.cpp) uses the same
enumeration and rejection rules throughout this interval. If there are
`k` missing four-sets and `t` missing triples, double counting the
incidences between them gives `3k ≤ 3t`. At a fixed total of `n` omissions
the enumeration includes each feasible `k` between zero and
`min(15, floor(n/2))` with `n−k ≤ 20`.

For each representative, the low traces are all possible closed profiles
consistent with height at most six, as detailed in the
[nineteenth-stratum packet](../exactly-nineteen-large-omissions/README.md).
There are 177,918 high-hole representatives in the remaining strata.
Of the 28,893,191 closure-height profiles over these representatives,
15,980,757 fail the strict-majority condition, 7,360,960 fail repair and
5,546,558 fail weighted frequency. The pair cap excludes all 4,916
surviving profiles, in 3,644 orbits. The tests use `L ≥ 6` for the number
of leaves without an upper cutoff. No optimizer or floating-point
calculation is involved. The per-stratum output is in [replay.log](replay.log).

## Replay

From this directory on Linux or WSL:

```sh
sha256sum -c SHA256SUMS
scratch=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror \
  ../exactly-nineteen-large-omissions/replay.cpp -o "$scratch/replay"
timeout 240s "$scratch/replay" 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 \
  > "$scratch/replay.log"
cmp replay.log "$scratch/replay.log"
```

The recorded GNU C++ 15.2.0 replay used one logical CPU on WSL2. A
single invocation covering all counts from 18 through 35 completed in
51.80 seconds with exit code zero. Its stdout matched the earlier
prototype, which used a next-combination bit-mask algorithm in place of
the final direct recursion for choosing the triples.
