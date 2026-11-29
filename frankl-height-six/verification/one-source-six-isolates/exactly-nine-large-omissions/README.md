# One source, six isolates: nine large omissions are impossible

**Written proof plus exact finite replay, not end-to-end Lean.** This excludes exactly nine missing source-containing traces of size at least three, in the remaining one-source exactly-six-isolate case. It uses the [prior eight-omission exclusion](../exactly-eight-large-omissions/README.md) and the same original height, ground-minimality and source-trace assumptions.

## Exhaustive higher-hole patterns

The six 5-sets and the top are forced. For each missing 4-set at least three of its contained triples must also be missing. For any three 4-sets, choose three such triples apiece; two choices share at most one triple, so the union has at least six. Thus four missing 4-sets would already entail ten large holes. The checker enumerates missing 4-set families of size zero through three up to isolate relabeling. For each, it chooses three missing triples within each missing 4-set and considers every way to complete that union to the required total number of missing triples. It retains one representative per orbit under the stabilizer of the missing 4-sets. This is exhaustive even when a 4-set has all four of its triples missing. The four counts are 312, 485, 107 and 2, totaling 906.

The existing closure, height and frequency census counts 4,074,713 closure-height eligible profiles over these representatives. After the majority, single-coordinate repair and weighted tests, 1,567 profiles in 1,089 stabilizer orbits remain. The [pair cap](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates) excludes 1,041 orbits.

## Generalized repair for two low markers

Use the notation of the [seven-omission actual-set proof](../seven-omission-residual-exclusion/README.md): B is the source-avoiding family, p is the size of the source-containing family, and the P-margins bound the corresponding doubled surpluses in B. Suppose the margins at x,y are m and 2−m with m≥2; other isolate margins are at most −m, and p>m. Actual leaves have deficit at least p. Smaller-ground minimality requires a strict majority in B, only possible at x.

Write s,t for the actual doubled surpluses at x,y. If |B| has parity opposite to m then s≤m−1 and t≤1−m, and a single-coordinate repair at x applies. With the same parity, if s<m then s≤m−2 while t≤2−m, again enough for that repair. If s=m but t<2−m then t≤−m and the repair still applies. Thus s=m and t=2−m. The numbers of 10 and 01 members differ by m−1, in favor of 10.

Delete m−1 members with flag 10, each inclusion-minimal among the remaining 10s. Each is join-irreducible: any union decomposition requires a proper submember with x and not y. Enough 10s exist since their original number exceeds that of the 01s by m−1. If an irreducible 11 were left, deleting it would make both x and y tied: x lost m occurrences and y lost one in a family reduced by m. Other surpluses rise by at most m. The resulting family is nonempty since |B|≥p>m; deleting irreducibles preserves union closure, smaller ground and the height bound. This contradiction shows that no irreducible 11 is left.

Every actual 11 member A therefore has at least m distinct 10 members below it. Otherwise choose the deletions to remove all its 10 submembers first. An inclusion-minimal 10 below A is inclusion-minimal among all 10s below itself, so is eligible at each step. Complete the remaining deletions elsewhere if necessary. Then A survives but its irreducible decomposition requires a 10 submember, a contradiction. In particular two distinct 10 submembers (using their union if incomparable) give a strict three-chain ending at any 11.

## Three active isolates

Choose a third isolate z to move into the free coordinates with the L leaves, and let H consist of the other three. Let h(T) be the length of the longest P-chain above trace T. For each a in H, require h(a+z), h(a+z+x), h(a+z+y), h(a+z+x+y) to be at least 5,4,4,3 respectively. Then among members with active trace {a}, the 00 slice has at most one member, both exclusive slices have height at most two, and the 11 slice has at most one member using the three-chain under every 11. As in the [earlier shared omission argument](../seven-omission-residual-exclusion/README.md#optional-pair-mask-31488), the two exclusive slices together have at most L+3 members: all cross unions equal the unique 11, forcing disjoint omissions on L+1 free coordinates. The total for active trace {a} is at most L+5.

Let ε bound the B family whose active trace is empty. It is zero when no safe trace of h<6 avoids H, or at most one when the union of all such traces has h≥5. The number avoiding the other two active isolates j,k is at least L+1+(d_j+d_k)/2, where d is doubled deficit. Therefore if the two smallest guaranteed active deficits sum to more than 8+2ε, the upper bound L+5+ε contradicts this lower bound. The checker applies this cut in three orbits. Its earlier unit-surplus mode has zero hits here and is not needed.

## Exact remaining certificates

For each of the 45 other orbits the replay reconstructs the actual-slice count inequalities, including the join-count bounds. It checks that a nonnegative integer combination gives nonnegative left coefficients and a strictly negative right side using BigInt. It requires neither an optimizer nor any cutoff on L. Nine omissions are therefore excluded. Ten or more, other structural cases and Lean integration remain.

    sha256sum -c SHA256SUMS
    node replay.cjs

Expected: 906 patterns, 1,041 pair-cap orbits, three structural-repair orbits and 45 verified arithmetic certificates.
