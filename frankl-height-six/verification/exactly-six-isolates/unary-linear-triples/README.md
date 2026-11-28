# Six-isolate height-six Frankl case: unary stars and triple designs

The [audited written argument](EXCLUDE-UNARY-DISJOINT-TRIPLES.md) excludes any weak ground-minimal counterexample
with exactly six isolates, unary forcing stars, and a block design made
of pairs and one or more **pairwise disjoint triples**. The [all-pair
case](../../exactly-five-isolates/complete-exclusion/SIX-ISOLATE-UNARY-ALL-PAIRS.md)
was already excluded.

An independent finite replay also excludes every nonempty linear triple
system with 4 through 8 sources, including overlapping triples, filling
uncovered pairs with ordinary blocks. This is an exact combinatorial
calculation on the witness bounds, not a Lean enumeration. Larger
overlapping systems, blocks of size at least four, and nonunary
configurations are not covered.

## Reproduce the enumeration

```sh
sha256sum -c SHA256SUMS
g++ -std=c++17 -O2 -Wall -Wextra -Werror replay.cpp -o replay
./replay
```

Every labeled linear triple system is enumerated once by scanning the
`binom(k,3)` candidate triples in a fixed order and never reusing an
underlying pair. Every anchor uses an exact connected-component count
of its quotient links. A monotone integer recurrence strengthens
the count of isolate-only atoms per block; the two largest incident
counts per exterior source bound the number of distinct mixed
one-star witnesses. A design is rejected only when a required fiber
lower bound exceeds its cap. The replay isolates the five source
counts; at eight it checks 231,576 designs.

The count uses the [already Lean-checked generic combined witness bound](../../exactly-five-isolates/lean-combined-witness-count/README.md).
The estimation of atom-derived indices and the six-isolate applications
are not yet formalized end to end in Lean.
