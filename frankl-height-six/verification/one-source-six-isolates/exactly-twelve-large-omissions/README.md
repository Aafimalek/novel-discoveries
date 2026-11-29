# One source, six isolates: twelve large omissions are impossible

**Written exclusion and exact replay, not a Lean theorem.** This handles exactly twelve missing source-containing traces of size at least three for a proposed weak ground-minimal height-six counterexample with exactly one forcing source and six isolates. By the [previous proof](../exactly-eleven-large-omissions/README.md), any remaining profile must omit at least thirteen larger traces.

Only rank-three and rank-four traces can be missing at these ranks: the co-isolate maxima force every five-set and the top. Counting missing triple incidences gives at most six missing four-sets, since each requires three missing triples and any triple belongs to at most three four-sets. The generator chooses the missing four-sets up to all permutations of the six coordinates. It chooses three forbidden triples below each and then fills in the rest, modulo the stabilizer of the four-sets. Every completion is thus covered. The numbers of patterns by number of missing four-sets are 249, 1477, 2238, 703, 37, 0 and 0.

The [optional-trace graph census](../exactly-ten-large-omissions/README.md) checks the closure and height conditions on lower traces and the existing necessary inequalities. It finds 8,088,378 closure-height eligible choices over 4,704 representatives. After majority, repair and weighted cuts, 2,345 choices remain in 1,720 orbits. The [pair cap](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates) excludes 1,708 orbits; the [unit-surplus](../exactly-ten-large-omissions/README.md) and [generalized three-active-isolate](../exactly-nine-large-omissions/README.md#three-active-isolates) arguments each remove one.

In the final ten orbits the verifier regenerates the size, frequency and actual-slice join inequalities and checks nonnegative integer combinations with nonnegative left coefficients and negative right sides, using BigInt. It checks every orbit and all ten certificate keys; the least negative bound is −62. No optimizer or cutoff on the leaf count occurs. Other configurations, thirteen or more holes and Lean verification remain open.

    sha256sum -c SHA256SUMS
    node replay.cjs
