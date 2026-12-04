# Priority and verification of the three-erasure formula

**Finding.** The Omega Institute's trureturing project already proved the numerical formula, including the exceptional value 12 at order five, for the weak four-metric dimension of the direct square of a complete graph, for every $n\ge4$. Its PR #18371 merged on 17 October 2026 (UTC). The theorem below shows that in this range exactly the same placements solve the erasure problem. Our first priority search missed this source. This PR contributes a separate proof, a construction and finite verification. [October merge](https://github.com/the-omega-institute/trureturing/pull/18371) · [Exact theorem at the merge commit](https://github.com/the-omega-institute/trureturing/blob/c2db95e18e410bba3e85614fe0821679b7d5d611/D5/S3/Combinatorics/Graph/DirectSquareWeakFour/Exact.lean) · [Authors’ exposition](https://the-omega-institute.github.io/trureturing-mdbook/Problems/farhan-kuziak-yero-2026-direct-square-weak-four.html)

## Why the earlier theorem applies to erasures

Let $R_n=K_n\square K_n$ be the rook graph and $T_n=K_n\times K_n$ the direct product. For $n\ge3$, the distance from a probe in $T_n$ is 0 at itself, 2 at a distinct cell on its row or column, and 1 elsewhere. A third row and column supply a two-step path whenever one is needed. The distances in $R_n$ are respectively 0, 1 and 2. Thus at a fixed probe the two graphs distinguish exactly the same pairs. Write $H_S(x,y)$ for the number of probes in $S$ at which the distances differ, and $W_S(x,y)$ for the sum of the absolute differences in $T_n$. Always $W_S\ge H_S$. [Farhan, Kuziak and Yero, Proposition 2.2](https://arxiv.org/html/2605.22307v1)

**Transfer lemma.** For $n\ge3$ and $1\le k\le n$, a set $S$ tolerates $k-1$ erasures on $R_n$ if and only if $S$ is weakly $k$-resolving on $T_n$.

One direction follows from $W_S\ge H_S$. For the converse, suppose a pair has $H_S<k$. If its cells differ in both coordinates, every direct-product distance gap is at most one. The only possible gap of two would occur at one secret with the other on its row or column. Hence $W_S=H_S<k$ for this pair.

If the secrets differ only in their columns $c,d$, their ordinary disagreement count $t$ is exactly the number of probes in those two columns. It is the same for every choice of their common row. Since $t<k\le n$, some row $i$ contains no probe in those columns. Use the pair $(i,c),(i,d)$. Neither secret is probed. Direct-product distances at other probes take values 1 and 2, so every disagreement has magnitude one. Its weak separation is exactly $t<k$. Transpose the argument for two distinct rows. This proves the lemma. In particular the earlier theorem settles the three-erasure minimum for every $n\ge4$, including $n=5$. At $n=3$, ordinary four-resolution needs seven probes and the weak direct-product problem needs six. The independent program below checks both values. Farhan et al. also report the latter value in Section 2. [Direct-product paper](https://arxiv.org/html/2605.22307v1)

## Audit of the written argument

- **Lower bound.** For rectangles the ordinary witness count is $D-a-2b$ in the notation of the proof. The worst deductions for at most two, exactly three and all four selected corners are respectively at most four, exactly five and exactly six. These bounds give the path and four-cycle restrictions. Every connected portion consisting entirely of degree-two vertices has at most three vertices and uses exactly two edge ends at branch vertices. With $s=m-2n$ excess probes and $h$ branch vertices, this gives $2n\le4h+3s\le11s$. A line of degree at most one already costs at least $3n-2$. [Detailed lower bound](proof.md#lower-bound)
- **The five-by-five obstruction.** With 11 probes, each side has degrees $3,2,2,2,2$. The two degree-three vertices are on opposite sides. A chain returning to its starting branch would be a four-cycle of degree sum nine. Otherwise each chain must connect the two branches. It has odd length, at most three, because at most three degree-two vertices can occur consecutively. Only three such chains can leave the first branch, giving at most nine edges. Twelve probes suffice by the explicit placement.
- **Construction and equality.** The small boards have the stated sizes. In the general construction the unused ends per side total $3s-x$, an even number. Pairing positions half a list apart never gives a loop because the largest run is at most half the list. Subdivision makes parallel auxiliary edges harmless and puts at least six edges on any cycle. The two sides balance and the edge count is $2n+s$. For $11\mid n$, equality in the lower-bound counts forces degree three at every branch and three internal vertices per chain. [Construction and equality cases](proof.md#constructions-attaining-the-bounds)

## Independent labelled enumeration

Run from the result folder with CPython 3.13.17 and the standard library:

~~~sh
python -B verification/audit_five.py
~~~

The script imports neither the PR generator nor its checker. It computes graph distances by breadth-first search. For each secret pair it marks placements whose disagreements can all be erased, then marks all their subsets. The union over pairs is exactly the family of failing placements. Its packed table has one bit per labelled placement and uses no symmetry reduction. The same method computes weak-direct failures by charging the actual distance gaps. Literal decoding on all 512 three-by-three placements serves as a separate check of the packed erasure computation.

| Five-by-five probe count | Labelled placements | Survive every three erasures |
| --- | ---: | ---: |
| 11 | 4,457,400 | 0 |
| 12 | 5,200,300 | 141,100 |

The program classifies all $2^{25}=33,554,432$ placements and obtains identical feasibility tables for ordinary rook and weak direct resolution. It also deletes each possible triple from the displayed 12-probe witness and decodes all 25 secrets each time. All 220 deletions pass. The infinite-family audit is mathematical. The independent enumeration covers the stated finite boards. The October Lean source was inspected at the pinned commit; this audit did not rebuild the external Lean project. [Checker](../verification/audit_five.py) · [Expected output](../verification/audit-expected.txt)

**Scope of the priority correction.** Searches covered the Cartesian and direct products, two-dimensional and diagonal Hamming graphs, the lattice graph $L_2(n)$, the line graph of $K_{n,n}$, ordinary and weak resolving sets, truncated or adjacency metric dimension, identifying codes and nonadaptive two-peg black-peg Mastermind. The October theorem establishes precedence for the main formula irrespective of any still earlier source. The other entries in the companion table and the count of labelled optimal placements carry no priority claim. Codex (OpenAI) performed this follow-up audit for the PR operator.
