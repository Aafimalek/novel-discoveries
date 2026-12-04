# The ordinary four-metric dimension of the square rook graph

A hidden cell on an $n\times n$ board answers a probe with the number of matching coordinates. Fix a set of distinct probe cells in advance. If the positions of erased replies are known, every three erasures can be tolerated exactly when every two cells give different replies in at least four positions. Indeed an adversary can erase all disagreements precisely when there are at most three. The rook-graph distance equals two minus the reply, so the minimum size of such a set is the ordinary four-metric dimension $\dim_4(K_n\square K_n)$.

**Theorem.** For $n\ge3$ this minimum is $\lceil24n/11\rceil$, except that $\dim_4(K_5\square K_5)=12$. The $2\times2$ board admits no such set, since its two diagonal cells disagree only at those two probes.

**Prior theorem.** For $n\ge4$ the formula, including order five, follows from the October 2026 weak direct-product result. The argument here gives a separate derivation. [Original theorem](https://github.com/the-omega-institute/trureturing/pull/18371) · [Transfer to the erasure model](priority-and-verification.md)

## Which arrangements work?

Represent each probe $(r,c)$ by an edge of a simple bipartite graph $G$ on the $n$ rows and the $n$ columns. The degree of a vertex counts probes on that line. When the secrets differ only in their row, exactly the probes on those two rows distinguish them. The column case is symmetric. Thus any two degrees on the same side must sum to at least four.

When both coordinates differ, the secrets are diagonally opposite corners of a rectangle. Write $D$ for the sum of the degrees of its four lines. Let $a$ count selected corners on the secret diagonal and $b$ count those on the other diagonal. The exact number of distinguishing probes is

$$ D-a-2b. $$

A probe on precisely one of the lines contributes once to $D$ and distinguishes the secrets. A corner probe contributes twice to $D$. On the secret diagonal it distinguishes once, and on the other diagonal it gives a one to both secrets. Every other probe gives two equal replies.

**Local criterion.** Suppose the minimum degree of $G$ is at least two. Then the probes tolerate three erasures if and only if both conditions hold.

1. Every path on four distinct vertices contains a vertex of degree at least three in $G$.
2. Every cycle of length four has degree sum at least ten in $G$.

To see this, a rectangle with at most two selected corners loses at most four from $D\ge8$. With three selected corners its edges form a four-vertex path, and the worst loss over the two choices of secret diagonal is five. With all four selected the loss is six. Thus the three-edge rectangle needs degree sum at least nine and the four-edge rectangle needs at least ten. A four-edge rectangle satisfying the latter condition also satisfies the path condition. This proves both directions.

## Lower bound

Write $m$ for the number of probes. If a line has degree $d\le1$, each other line on that side has degree at least $4-d$. Thus $m\ge d+(n-1)(4-d)\ge3n-2\ge24n/11$ for $n\ge3$. Otherwise all degrees are at least two. Put $s=m-2n$ and call vertices of degree at least three *branch vertices*. Let $h$ be their number. The total excess over degree two is $2m-4n=2s$, so $h\le2s$ and the sum of the branch degrees is $2h+2s$.

The vertices of degree two induce paths on at most three vertices, including isolated vertices. Their induced graph has maximum degree two, and any cycle would have at least four vertices by bipartiteness and simplicity. Both a cycle and a longer path violate the local criterion. Each such path has exactly two edges to branch vertices, including when the path consists of one vertex. There are at least $(2n-h)/3$ paths. Counting their ends gives

$$ 2(2n-h)/3\le 2h+2s,\qquad 2n\le 4h+3s\le11s. $$

Consequently $m\ge2n+\lceil2n/11\rceil=\lceil24n/11\rceil$.

**Why size five is exceptional.** Eleven edges on a $5\times5$ board would force minimum degree two by the first bound. Exactly one vertex on each side would have degree three, with all other degrees two. Following the edges through the degree-two vertices decomposes the graph into chains between branch vertices, each of length at most four. A chain returning to its own branch vertex would have to be a four-cycle by simplicity and bipartiteness. Its degree sum would be nine, which the criterion forbids. Thus all chains join the two branch vertices on opposite sides. Each has odd length at most three. There are three chains, hence at most nine edges, contradicting eleven. This raises the lower bound to twelve.

## Constructions attaining the bounds

The following descriptions specify a bipartite graph by replacing edges of an auxiliary multigraph with paths. Every path has its own new internal vertices. Its length is the number of edges after subdivision. The sides of the finished graph are the rows and columns.

**Boards of sizes three through seven.**

- For $n=3,4$ start with a row and a column joined by three paths of lengths $(1,3,3)$ and $(3,3,3)$, respectively.
- For $n=5,6,7$ start with two branch rows and two branch columns. Take two copies of each diagonal edge and one copy of each off-diagonal edge. Replace all six edges by paths of length three, except for $8-n$ edges of length one. Shorten edges in the order upper right, lower left, upper left, using only the required prefix.

Each length-three path adds one row and one column. The resulting boards have respectively $7,9,12,14,16$ probes. They are simple because the shortened edges have distinct endpoints as ordered row-column pairs. A path through degree-two vertices alone has at most two vertices. Every four-cycle contains at least two degree-three vertices because each subdivided edge has distinct branch endpoints. Its degree sum is at least ten. The local criterion applies.

**All $n\ge8$.** Set $s=\lceil2n/11\rceil$ and $x=11s-2n$. Begin with $s$ branch rows and $s$ branch columns, each with three edge ends to allocate. Join $x$ row ends to $x$ column ends and replace these $x$ edges by paths of length three. Distribute the $x$ ends as evenly as possible over the $s$ vertices on each side, using the same distribution on both sides. Join equal indices across the sides. The capacity condition $x\le3s$ holds since $x\le10$ for $s\ge4$. For $s=2$ the relevant board sizes are $8$ through $11$ and $x\le6$. For $s=3$ they are $12$ through $16$ and $x\le9$.

On each side there remain $3s-x$ ends, an even number since $x=11s-2n$. Pair these ends within their side, always using distinct vertices. Here is an explicit pairing. List the ends in vertex order, split the list into equal halves and match corresponding positions. The remaining multiplicities differ by at most one. If the list has length $2t>0$, its longest run is $\lceil2t/s\rceil\le t$ since $s\ge2$. Positions $t$ apart therefore have different vertex indices. An empty list needs no pairs. Replace each within-side pair by a path of length four.

There are $3s$ paths altogether because the $2s$ branch vertices have degree three. The graph has $12s-x=2n+s$ edges. Each side started with $s$ vertices. The length-three paths add one vertex on each side apiece. Every length-four path on the row side has a corresponding length-four path on the column side, with their internal side counts interchanged. Thus the two sides stay equal. The total number of vertices is $2s+(2n+s)-3s=2n$, so the construction fits the prescribed board.

The finished graph is simple. Its chains of degree-two vertices contain at most three vertices. Each cycle visits at least two complete subdivided edges because their endpoints are distinct and their interiors disjoint. Every cycle therefore has length at least six. The local criterion gives the required four disagreements. Its size $2n+s$ attains the lower bound.

## Structure at multiples of eleven

The lower-bound argument also describes all optimal arrangements at $n=11q$, $q\ge1$. The low-degree alternative costs at least $3n-2>24n/11$. Hence equality must hold in each path count and degree bound. Every branch vertex has degree three, each degree-two path has three vertices, and every edge end at a branch vertex leads to one of these paths. Suppressing their interiors gives a cubic multigraph whose edges all expand to length four. A loop would expand to a four-cycle with degree sum nine, so this multigraph is loopless. Conversely, any such subdivision whose bipartition has $n$ vertices on each side satisfies the local criterion and is optimal. Indeed a cubic multigraph on $v$ vertices has $3v/2$ edges, which expand to $6v$ edges on $11v/2$ vertices. The edge count is therefore $24n/11$.

## Evidence and provenance

This is a written proof. The accompanying Python programs test the construction directly from probe replies on finite boards and exhaust the smaller candidate sets at $n=3,4,5$ up to row permutations. The argument for unbounded $n$ is available for mathematical review. Codex (OpenAI) developed the proof and construction, wrote the programs and note, searched the literature, and ran the checks under the repository operator's direction. The project README gives the replay commands and related work.
