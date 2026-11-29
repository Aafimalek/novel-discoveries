# One source, six isolates: two profiles remain at seven large omissions

**Partial written classification with exact certificate replay; not end-to-end Lean verification.** The [six-omission exclusion](../exactly-six-large-omissions/README.md) shows that at least seven traces of size three or greater must be missing. This note narrows the case of exactly seven omissions to two explicit profiles up to isolate relabeling. It does not assert either profile is realizable.

All five-sets and the top are mandatory. For each missing 4-set at least three of its four triples must be missing. At seven omissions there are three possibilities:

- Seven triples: 161 orbits under all coordinate permutations.
- One 4-set and six triples, at least three inside the 4-set: 74 orbits under the stabilizer of a fixed 4-set.
- Two 4-sets and five triples: the 4-sets must meet in a triple, and that triple must be missing together with two other triples in each 4-set. Fixing the unordered pair of masks 15 and 23, the checker enumerates the remaining two orbits under its setwise stabilizer.

Three 4-sets are impossible at seven omissions, since already two would require at least five missing triples. The replay generates all 237 patterns and runs the same closure, height, repair and weighted-frequency checks as the six-omission proof. It counts 2,221,777 closure-height eligible choices over the representatives. The tests leave 728 profiles in 425 stabilizer orbits. The same pair cap excludes 373 of these orbits (594 labeled profiles). Exact nonnegative integer combinations of the prior slice and join inequalities exclude another 50 orbits. The checker rebuilds every inequality and replays the certificate arithmetic in BigInt, with no LP solver.

The two remaining profiles have common missing trace masks `[7,11,13,14,15,19,35]`. The only selected singleton has mask 32, and the empty trace is absent. Their optional pair bitmasks are 29440 and 31488, in ascending order by the pair's coordinate mask. Their frequency margins `|P|−2 f_P(i)` are respectively `[1,1,-7,-7,-15,-17]` and `[2,0,-6,-6,-14,-18]`.

These are unresolved trace profiles, not counterexamples. The next step is to use the structure of the actual leaf sets rather than repeating the same linear relaxation.

    sha256sum -c SHA256SUMS
    node replay.cjs
