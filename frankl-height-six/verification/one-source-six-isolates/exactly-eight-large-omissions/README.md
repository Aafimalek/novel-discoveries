# One source, six isolates: eight large omissions are impossible

**Written exclusion with exact certificate replay; not an end-to-end Lean proof.** This excludes exactly eight missing source-containing isolate traces of cardinality at least three, under the hypotheses of the preceding [one-source, six-isolate analysis](../seven-omission-residual-exclusion/README.md). Combined with the earlier cases, at least nine such traces must be missing.

The five-sets and full trace are mandatory. Each missing 4-set forces at least three missing triples inside it. If three 4-sets are missing, choose three missing triples inside each. Two of these collections share at most one triple, so their total union has size at least 9−3=6. With the three 4-sets this is at least nine large omissions. Thus the eight-omission case has at most two missing 4-sets.

The replay generates 249 orbits of eight triples, and 212 orbits with one 4-set and seven triples. Two distinct 4-sets in a six-point ground intersect in two or three coordinates, represented by masks (15,51) and (15,23). For each pair, the replay exhausts six-triple choices having at least three holes inside each 4-set, and quotients by the setwise stabilizer of the pair. This gives 21 more patterns, for 482 total.

The census checks union closure and height for the optional empty trace, singleton traces, and pair traces. It reproduces 3,091,564 choices passing those checks over the 482 representatives. The [frequency, repair and weighted cuts](../at-most-three-large-omissions/README.md) leave 1,404 profiles in 785 stabilizer orbits. The [pair cap](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates) excludes 711 orbits (1,305 labeled profiles). In each of the other 74 orbits, a nonnegative integer combination of the actual-slice inequalities has a nonnegative left vector and a strictly negative right side. The checker regenerates all inequalities and verifies those certificates with BigInt. It needs no solver and does not limit the number of leaves.

    sha256sum -c SHA256SUMS
    node replay.cjs

The final unresolved-orbit list must be empty. Nine or more omissions, other structural configurations, and full Lean verification remain open.
