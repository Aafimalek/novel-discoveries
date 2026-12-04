# The remaining erasure counts on a square board

Let $M_k(n)$ denote the minimum number of distinct, fixed probes that distinguish every two cells in at least $k$ replies. This tolerates any $k-1$ erased replies at known positions. Throughout, $n\ge3$. We use the row-column graph and rectangle count $D-a-2b$ from the [four-disagreement proof](proof.md).

| Required disagreements | $M_k(n)$ |
| --- | --- |
| $k=1$ | $\lfloor(4n-2)/3\rfloor$ (Cáceres et al., Theorem 6.1) |
| $k=2$ | $\lceil4n/3\rceil$ |
| $k=3$ | $2n$ |
| $k=4$ | $\lceil24n/11\rceil$, with $12$ at $n=5$ |
| even $k=2r\ge6$ | $rn$ |
| odd $k=2r-1\ge5$ | $rn-1$ |

The last two rows apply through $k=2n$. Any two cells differing only in their row have just $2n$ potential witnesses, so larger $k$ is impossible. The first row is the established metric dimension of the Cartesian product of two complete graphs. [Cáceres et al.](https://arxiv.org/abs/math/0507527)

For the zero-erasure replay at $n\ge4$, the generator places the star forest described below on a board of side $n-1$ and leaves the last row and column empty. This has the size in the first row of the table. It meets the resolving-set criterion of Cáceres et al., Lemma 6.2, since it has one empty line on each side and no probe isolated in both its row and column. For $n=3$ the three probes $(0,0),(1,0),(2,1)$ also meet their criterion.

For $k\le n$, ordinary rook resolution and weak direct-product resolution select exactly the same sets. The rows for $k=2,3$ therefore also follow from Farhan, Kuziak and Yero, including their finite values at side three. The $k=4$ row at $n\ge4$ follows from the subsequent October theorem. The table collects exact values without a claim of priority. [Direct-product paper](https://arxiv.org/html/2605.22307v1) · [Transfer and priority](priority-and-verification.md)

## Two required disagreements

An isolated line forces every other degree on its side to be at least two, giving at least $2n-2\ge\lceil4n/3\rceil$ edges. Assume minimum degree at least one. If there is no single-edge component, each connected component has at least three vertices. A connected component on $v\ge3$ vertices has at least $v-1\ge2v/3$ edges. Summing gives the desired lower bound.

If there is a single-edge component $uv$, consider any other edge $ab$, with $u,a$ rows. Use $ub$ and $av$ as secrets. The two selected corners $uv,ab$ lie on the other diagonal, giving $d(a)+d(b)-2$ disagreements. Hence $d(a)+d(b)\ge4$. This rules out any further component of size two or three. Every remaining component on $v\ge4$ vertices has at least $3v/4$ edges. In total this gives at least $1+3(2n-2)/4\ge4n/3$.

For the matching upper bound, take disjoint stars with at least two leaves. All line degrees are positive. A rectangle contains at most two selected corners, since three would form a path on four vertices. With zero or one corner the degree sum is at least four and the loss at most two. With two adjacent selected corners their shared vertex has degree at least two, giving degree sum at least five and loss at most three. With two opposite selected corners each edge has endpoint degree sum at least three, giving degree sum at least six and loss at most four. All cases leave at least two disagreements.

A square block of side three uses two two-leaf stars with centers on opposite sides. A square block of side four uses two three-leaf stars with centers on opposite sides. A square block of side five uses two two-leaf stars centered on rows and one three-leaf star centered on a column. These use four, six and seven edges respectively. Starting with the corresponding block for $n\bmod3$, add disjoint side-three blocks. The union stays a star forest and its size increases by exactly four per block, attaining $\lceil4n/3\rceil$.

## Three and five or more required disagreements

Use the published weak $k$-metric dimension as a lower bound. Each differing integer reply contributes at least one to the sum of absolute reply differences. Thus every ordinary $k$-resolving set is also weakly $k$-resolving. Theorem 1.1 of Fernández et al. gives lower bounds $2n$ at $k=3$, $rn$ at even $k=2r\ge6$ and $rn-1$ at odd $k=2r-1\ge5$. The cyclic diagonals used below also occur in their weak-metric construction. The upper bounds here check the count of distinct disagreements. [Fernández et al.](https://arxiv.org/html/2505.19642v1)

For $k=3$ select $(i,i)$ and $(i,i+1)$ modulo $n$. The incidence graph is one cycle of length $2n\ge6$. Every line has degree two. For unequal rows and columns a rectangle contains at most three selected corners, losing at most five from $D=8$. For one-coordinate differences there are four witnesses.

For even $k=2r\ge6$, select all $(i,i+j)$ modulo $n$, $0\le j<r$. This simple graph is $r$-regular. Same-side degree pairs sum to $2r$. In any rectangle $D=4r$ and $a+2b\le6$. Hence the count is at least $4r-6\ge2r$.

For odd $k=2r-1\ge5$, delete the probe $(0,0)$ from the preceding $r$-regular construction. There is one degree deficit on each side and same-side degree pairs sum to at least $2r-1$. A rectangle containing at most one deficit has $D\ge4r-1$ and loses at most six. A rectangle containing both deficits includes the missing corner $(0,0)$, so $D=4r-2$ and it loses at most five. Either way there are at least $4r-7\ge2r-1$ disagreements. This completes the table.

Codex (OpenAI) derived and wrote these arguments and implemented the checks. The source of each imported bound is given above.
