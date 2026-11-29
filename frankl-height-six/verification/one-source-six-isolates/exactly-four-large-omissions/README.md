# One source, exactly six isolates: four large omissions are impossible

**Written exclusion with a replayed exact certificate; not an end-to-end Lean proof.** Together with the [at-most-three exclusion](../at-most-three-large-omissions/README.md), this shows that the source-containing traces in this case must omit at least five traces of cardinality at least three.

The structural assumptions, repair and weighted test follow the preceding proof. The possible sets of exactly four missing large traces are:

- Four triples, in the 21 classes generated under the six-coordinate permutation group.
- One 4-set and three triples contained in it. If two of the four triples in the 4-set were present, their union would force the 4-set; hence at least three of them are missing. This uses all four omissions and leaves exactly one orbit. Ranks five and six are mandatory.

For each of these 22 patterns the checker tries all choices of ranks zero through two. It enforces union closure by testing the singleton-pair condition and then every pair of selected subsets of every missing high trace. The longest-chain calculation and the height and frequency cuts are unchanged. This replay **does not use the pair filter**. At the 22 representatives the count passing union closure and height is 791,323. After eliminating the no-majority, repair, and weighted cases, the 428 survivors belong to 28 orbits under the stabilizer of the high holes for the chosen representative.

For each orbit, the replay constructs the same actual-slice inequalities, including the [join count](../at-most-three-large-omissions/README.md#coupling-the-actual-slices). It verifies exact nonnegative integer multipliers, a nonnegative left vector and a strictly negative right side; the variables include the nonnegative excess number of leaves L−6. LP was used only to discover the multipliers, not to check them. Certificate arithmetic uses BigInt. No profile with exactly four omissions survives, for any L≥6. The five-or-more omission case and full Lean verification remain open.

    sha256sum -c SHA256SUMS
    node replay.cjs

Expected: `{"patterns":22,"closed":791323,"survivors":428,"proved":28}`.
