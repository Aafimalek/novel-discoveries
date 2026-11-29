# One source, exactly six isolates: five large omissions are impossible

**Written exclusion with exact finite replay, not end-to-end Lean verification.** In a weak ground-minimal height-six counterexample with one forcing source and six isolates, the source-containing isolate trace family must omit at least six traces of cardinality at least three. The [earlier checks](../exactly-four-large-omissions/README.md) handle zero through four omissions. This note treats exactly five.

The five-sets and top must be present. Each missing 4-set needs at least three missing triples contained in it. Two distinct 4-sets share at most one triple, so two missing 4-sets would require at least five distinct missing triples, for at least seven omissions in total. Thus exactly five large omissions can only be five triples, or one 4-set together with four triples of which at least three are inside that 4-set.

The replay generates the 43 permutation orbits of five triples, and finds five additional orbits by fixing the single missing 4-set and enumerating all four-triple choices under its stabilizer. At the 48 representatives the program exhausts ranks zero through two, reproducing 1,049,694 profiles that pass union closure and the height cap at those representatives. It uses the [repair, height and weighted frequency tests](../at-most-three-large-omissions/README.md), without the separate pair filter. There are 154 surviving profiles in 78 stabilizer orbits.

For each survivor orbit, we reconstruct the frequency and actual-slice count inequalities, including the join bounds. A nonnegative integer combination has a nonnegative left vector and strictly negative right side in all 78 cases. The replay checks this with BigInt and needs no solver. Since the excess leaf count L−6 is one of the nonnegative variables, no finite cutoff on L is used. Six or more large omissions and the full Lean proof remain open.

    sha256sum -c SHA256SUMS
    node replay.cjs

Expected: `{"patterns":48,"closed":1049694,"survivors":154,"proved":78}`.
