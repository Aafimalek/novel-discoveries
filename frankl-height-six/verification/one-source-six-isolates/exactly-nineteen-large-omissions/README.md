# The nineteen-omission stratum

This written and computational exclusion applies to a weak ground-minimal
height-six Frankl counterexample with exactly one forcing source and six
isolates. In that configuration the source-containing isolate-trace family
cannot have exactly nineteen omissions of cardinality at least three. The
[earlier packets](../exactly-eighteen-large-omissions/README.md) exclude zero
through eighteen.

The co-isolate maxima force every five-set and the top into the source profile
`P`. If a four-set is absent, at least three of its four triples are absent
by union closure. Each triple is in three four-sets, so if `k` four-sets are
absent there are at least `k` absent triples. Consequently `k ≤ 9` here.

The [C++ checker](replay.cpp) enumerates all size-`k` four-set hole families
up to the six-isolate permutation group. Fixing each such family, it
enumerates every size-`(19−k)` triple mask satisfying the incidence test,
up to the stabilizer of the four-set holes. The [independent replay](replay-archive-19.cjs)
reuses the archived JavaScript construction. It first chooses three
missing triples below each absent four-set and then fills the remaining
triple holes.

For fixed holes, the C++ checker tests all potentially present pairs of
distinct traces whose union is a high hole. Both high traces present make
the holes impossible. One optional trace is banned and two optional traces
make a conflict. The only possible missing union of rank at most two is
the pair formed by two chosen singletons. After choosing the singletons
the checker requires these pairs and branches on every other compatible
optional pair. The empty trace is tested separately. For each trace `t`,
descending one-bit extensions compute the longest `P`-chain above `t`,
allowing absent traces to be skipped. This also imposes height at most six.
The counts are for labeled low traces over one representative of each
high-hole orbit.

The [majority, repair and weighted tests](../at-most-three-large-omissions/README.md)
apply with `L ≥ 6` leaves. They leave 2,835 of 10,347,638 closure-height
profiles over 35,730 high-hole representatives. All survivors, in 2,174
stabilizer orbits, meet the strict [pair-cap contradiction](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates).
The calculation uses only small integer heights, frequencies, weights and
counts. There is no solver or upper bound on `L`.

## Replay

From this directory on Linux or WSL, with GNU C++ 15.2.0 and Node 26.13.1
as used for this packet:

```sh
sha256sum -c SHA256SUMS
g++ -std=c++20 -O3 -Wall -Wextra -Werror replay.cpp -o /tmp/frankl-replay
timeout 240s /tmp/frankl-replay 18 19 > /tmp/frankl-replay-18-19.log
cmp replay.log /tmp/frankl-replay-18-19.log
timeout 240s node ../exactly-eighteen-large-omissions/replay.cjs > /tmp/frankl-archive-18.log
cmp ../exactly-eighteen-large-omissions/replay.log /tmp/frankl-archive-18.log
timeout 540s node replay-archive-19.cjs > /tmp/frankl-archive-19.log
cmp replay-archive-19.log /tmp/frankl-archive-19.log
```

The C++ control at eighteen omissions matches each archived filter count.
The unmodified archived eighteen-omission replay passed, as did the
independent nineteen-omission replay. Both implementations give the
same nineteen-omission type counts, filter counts and survivor orbit
count. This packet contains no Lean theorem.

The [follow-up packet](../remaining-large-omissions/README.md) covers
twenty through thirty-five with the same C++ checker.
