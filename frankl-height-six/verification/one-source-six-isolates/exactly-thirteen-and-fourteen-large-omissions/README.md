# One source, six isolates: thirteen and fourteen large omissions are impossible

**Written/computational exclusion, not a Lean theorem.** In a proposed weak ground-minimal Frankl counterexample of height six with one forcing source and exactly six isolates, the source-containing profile must omit at least fifteen traces of size at least three. This extends the [twelve-omission result](../exactly-twelve-large-omissions/README.md). It does not exclude fifteen or more omissions or prove the general height-six statement.

The co-isolate maxima force all five-sets and the top. A missing four-set forces at least three missing triples below it, and each triple is below at most three four-sets; thus at most seven four-sets can be missing here. For each number of missing four-sets, the replay enumerates those families modulo isolate permutations, chooses three required holes below every chosen four-set, and fills out the triple-hole family modulo the stabilizer. The lower-trace census uses the [existing closure, height, and frequency tests](../exactly-ten-large-omissions/README.md). It eliminates lower choices up to symmetries of the chosen higher holes.

| Larger omissions | Higher profiles | Closure-height choices | Surviving orbits | Pair cap | Structural | BigInt certificates |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 7,366 | 9,485,856 | 1,844 | 1,837 | 2 | 5 |
| 14 | 11,014 | 10,769,391 | 1,989 | 1,985 | 2 | 2 |

The thirteen-hole structural exclusions are the earlier two three-active-isolate tests. The fourteen-hole certificates have right side −86; the verifier checks all nonnegative multiplier combinations exactly, not by an LP solver.

For the last two fourteen-hole profiles, write (x,y) for the markers 1 and 2, (H) for the active isolate bits 4, 8, 16, (z) for the free isolate bit 32, and (L) for the number of leaves. Their marker margins are respectively (2,0) and (3,−1). The [two-marker repair](../exactly-nine-large-omissions/README.md#generalized-repair-for-two-low-markers) requires every actual 11 member to contain an actual 10 member. For an 11 whose active trace is {4}, that 10 member must have active trace either empty or {4}. The verifier rules out both. Thus the active trace {4} has only 00 and 01 slices. The chains above masks 36 and 38 have lengths at least five and four, so 00 has at most one member and 01 has height at most two on (L+1) free coordinates. Their combined size is at most (L+3) by the height-two bound (proper members below the top have pairwise disjoint nonempty omissions). The active-empty trace contributes at most ε, zero or one, as its permitted union is below a five-chain when it exists. Inclusion–exclusion on the other two active isolates, together with the full-trace lower bound, gives at least (L+1+(d_8+d_{16})/2) members avoiding both. The verified strict inequality (d_8+d_{16}>4+2ε) contradicts the upper bound (L+3+ε).

Run `node thirteen.cjs && node fourteen.cjs`. Both are standalone; the expected output is in `replay.log`.
