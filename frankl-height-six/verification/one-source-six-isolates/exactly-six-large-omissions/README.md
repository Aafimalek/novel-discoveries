# One source, exactly six isolates: six large omissions are impossible

**Written exclusion with replayed exact finite certificates, not an end-to-end Lean proof.** In the one-source, six-isolate case of a proposed weak ground-minimal counterexample of height six, the source-containing isolate trace family P must omit at least seven traces of cardinality at least three. The [previous proof](../exactly-five-large-omissions/README.md) covers at most five omissions.

The co-isolate maxima force all five-sets and the top. A missing 4-set forces at least three missing triples inside it; two different 4-sets share at most one triple, so two missing 4-sets require at least seven large holes in total. With exactly six omissions the checker enumerates 94 permutation orbits of six triples and 20 orbits of one 4-set plus five triples. It fixes the missing 4-set for the latter and uses its stabilizer.

For each representative the census decides the 21 singleton and pair traces, and the empty trace. To enforce union closure it requires pair traces formed by two selected singletons and tests every way to unite two present proper subsets to an absent high trace. A seven-member chain in a six-point cube has every rank. The height test therefore only forbids adding the empty trace when a selected singleton and an incident selected pair extend with four selected high ranks. There are 1,596,509 closure- and height-eligible choices over the 114 representatives. The earlier [majority, repair and weighted tests](../at-most-three-large-omissions/README.md) leave 547 labeled profiles in 218 stabilizer orbits.

## Pair cap on two isolates

Use I for the isolate set, L for the number of leaves, and B for the family avoiding the source. For isolates i and j, let u be the union of all safe traces avoiding both. The family within B avoiding i and j is union-closed and uses only the leaves and isolates in u. If h(u)≥4, a four-member chain of source-containing sets extends every chain in this family. Its height is at most two, and it has size at most L+|u|+1 by the disjoint omissions bound. The empty family also meets the bound.

On the other hand, the two weak half bounds for the full family imply that the number containing both i,j is at most the number containing neither. In the source-containing family the former minus the latter is f_P(i)+f_P(j)−|P|. Within B the number containing both is at least L+1 from the full isolate-trace slice. Thus the number in B avoiding both is at least L+1+f_P(i)+f_P(j)−|P|. If the last bonus exceeds |u|, the two bounds contradict. This is the [previous pair cap](../../exactly-four-isolates/theorem-note.md) applied without assuming equal leaf supports.

The pair cap eliminates 473 labeled profiles in 181 orbits. For the other 37 orbits the checker combines the exact linear inequalities from the [slice and join proof](../at-most-three-large-omissions/README.md#coupling-the-actual-slices). It checks nonnegative integer multipliers, nonnegative combined left-hand coefficients and a negative right side with BigInt. No solver is needed to replay. These tests hold for every L≥6, not just a bounded search in L. Seven or more omissions remain open.

    sha256sum -c SHA256SUMS
    node replay.cjs

Expected: `{"patterns":114,"labelPair":473,"orbits":218,"orbitPair":181,"checked":37}`.
