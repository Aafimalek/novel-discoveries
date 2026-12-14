# No oriented clique of maximum degree five has order eighteen

> **Update.** This note covers only order 18. Order 17 has since been excluded as well, so the maximum order is exactly **16**. Lean proves `DegreeFiveOClique.upper16`, `no_order17` and `maximum16` with only the standard axioms ([audit](order17/profile/Upper16.audit.txt)). The full manuscript, covering both orders, is [degree-five-oriented-cliques.tex](degree-five-oriented-cliques.tex) ([PDF on Zenodo](https://zenodo.org/records/25209640/files/degree-five-oriented-cliques.pdf?download=1)).

Aafi Khan Malek, independent researcher

## Statement and scope

Dybizbański, Ochem, Pinlou, and Szepietowski showed that the maximum order of an oriented clique with maximum degree five is between 16 and 18 (Corollary 25 of *Oriented cliques and colorings of graphs with low maximum degree*, Discrete Mathematics 343 (2020), 111829, [DOI](https://doi.org/10.1016/j.disc.2020.111829), [full text](https://www.lirmm.fr/~pinlou/pdf/dops20.pdf)). Here we exclude order 18, which reduces the range to 16–17. Order 17 is excluded by the separate computer-assisted proof described in the [order-17 notes](order17/README.md) and the [full manuscript](degree-five-oriented-cliques.tex). Neither result bounds the oriented chromatic number of arbitrary graphs.

An oriented graph has neither loops nor opposite arcs. It is an oriented clique if every distinct unordered pair of vertices is joined by a directed path of length one or two in at least one direction. Degrees here are total degrees, not just outdegrees.

## Saturation

Write $d^-(v),d^+(v)$ for the in- and outdegrees. If the order is $n$, there are $\binom n2$ pairs to be joined. The number of arcs plus the number of directed two-paths is
$$
\sum_v \bigl((d^-(v)+d^+(v))/2+d^-(v)d^+(v)\bigr)\le 17n/2.
$$
The maximum summand occurs only at degree splits $(2,3)$ and $(3,2)$. Thus $n\le18$. If $n=18$, every vertex has one of those splits and every pair has exactly one connecting arc or directed two-path. Two-paths with coincident endpoints are impossible because opposite arcs are forbidden. The number of outdegree-three vertices equals the number of outdegree-two vertices, because total indegree equals total outdegree. Denote these two sets by $P,N$; each has nine vertices.

## The two type classes are directed 9-cycles

Fix a vertex $v$. There are 12 directed two-paths with endpoint $v$: five other vertices are adjacent to $v$, and each of the remaining 12 must be reached by exactly one such path. Counting the two-paths by their middles yields
$$
12=\sum_{v\to u}d^+(u)+\sum_{u\to v}d^-(u)
  =10+|N^+(v)\cap P|+|N^-(v)\cap N|.
$$
For $v\in P$, the last two counts add to $2+d_P^+(v)-d_P^-(v)$, so $d_P^+=d_P^-$; for $v\in N$ the same reasoning gives $d_N^+=d_N^-$. Let $s(v)$ be this common internal in- and outdegree. Let $e$ be the number of internal arcs on $P$, which equals the number on $N$ by counting total degree on each side: both sides have total degree 45 and see the same crossing arcs.

Count the unordered pairs within $P$ by their unique connection. There are $e$ arcs, $\sum_{v\in P}s(v)^2$ two-paths with a middle in $P$, and $\sum_{v\in N}(2-s(v))(3-s(v))$ two-paths with a middle in $N$. Thus
$$
36=e+54-5e+\sum_v s(v)^2.
$$
Consequently $\sum_v(s(v)-1)^2=(4e-18)-4e+18=0$, so $s(v)=1$ everywhere. In either type class, the oriented graph is therefore a disjoint union of directed cycles. Length 3 is impossible because an adjacent pair also has a directed two-path. Length 4 is impossible because each opposite pair has two directed two-paths. Lengths 1 and 2 are forbidden by definition. A partition of nine into lengths at least five has only one part. Each type class is one directed 9-cycle.

## The last obstruction

Number $P$ around its directed cycle, using subscripts modulo 9. Each $N$ vertex has one outgoing arc to $P$, and each $P$ vertex has one incoming arc from $N$; label $N_i$ so that $N_i\to P_i$. Write $B_{ij}=1$ if $P_i\to N_j$.

For a pair $P_i,P_j$, the connections through $N$ have indicators $B_{ij}$ and $B_{ji}$. Therefore $B_{ij}+B_{ji}=0$ for cyclic distance one or two, and is 1 for cyclic distance three or four. For $N_i,N_j$ the connections through $P$ have the **same** indicators. Consequently the squares of the two undirected 9-cycles coincide on the same set of labels.

In the square of the standard 9-cycle, adjacent labels at cycle distance one have two common neighbors, whereas labels at cycle distance two have one common neighbor. Any adjacent pair in another 9-cycle has two common neighbors in that cycle's square. Therefore the undirected $N$-cycle can only use edges of the undirected $P$-cycle, and must be that cycle. Its orientation is either forward or reverse.

If forward, $N_i\to N_{i+1}\to P_{i+1}$ and $N_i\to P_i\to P_{i+1}$ duplicate a connection, impossible. Thus $N_i\to N_{i-1}$.

Now the pair $P_i,N_{i+2}$ cannot have an arc or a directed two-path from $N_{i+2}$ to $P_i$, by the matching and the two internal cycles. A two-path from $P_i$ through $P_{i+1}$ is excluded because $B_{i+1,i+2}=0$. Its only possible connection is through $N_{i+3}$, so $B_{i,i+3}=1$. Similarly for $P_i,N_{i-2}$ the only possible connection is through $P_{i+1}$, so $B_{i+1,i-2}=1$. Substituting $i+2$ for $i$ in the latter gives $B_{i+3,i}=1$. These two entries are forbidden together by the uniqueness of the connection between $P_i$ and $P_{i+3}$. This contradiction rules out order 18.

## Computation and attribution

The mathematical proof above is independent of search. The initial witness search at order 17 is exploratory; a timeout or near miss is not a nonexistence certificate. AI assistance was used for discovery, verification code, formalization, and drafting. The 2020 authors' result supplies the order-16 construction and the earlier upper bound.

## Formal verification

The Lean proof uses an equivalent signed double count for the two-cycle step, and then verifies the complete graph relabeling and the final incompatibility. The top-level theorem is [Main.lean](Main.lean), `DegreeFiveOClique.upper17`. It needs no graph enumeration or external solver result. The axiom audit reports only the standard Lean axioms. The lower witness is checked separately in [Lower.lean](Lower.lean).
