# A sharp bound for the largest of four to eight normalized sign tests

Let $X$ have independent uniform signs in $d$ coordinates. For a real matrix with $k$ Euclidean unit rows, let $\beta(A)=\mathbb E\max_{1\le i\le k}|\langle a_i,X\rangle|$.

**Theorem (computer-assisted).** For all integers $4\le d\le8$ and $4\le k\le8$,
$$\max_{A\in\mathbb R^{k\times d}}\beta(A)=\frac{(8-k)\sqrt3+2(k-4)}4.$$

In particular the square optima in dimensions 6, 7 and 8 are $1+\sqrt3/2$, $(6+\sqrt3)/4$ and $2$. Steinerberger reported the corresponding lower bounds and candidate matrices. The upper bound proved here applies to every choice of real unit rows. [Steinerberger, §§2.6–2.8](https://arxiv.org/pdf/2402.03205)

## A bound for one row

Pad the direction with zeros to work in dimension eight. Put $t=2\sqrt3-2$ and $B=32(2-\sqrt3)$. For any set $S$ of vertices of $\{-1,1\}^8$ containing at most one point from every antipodal pair, write $m=|S|$ and $v(S)=\sum_{x\in S}x$. The key inequality is
$$\|v(S)\|_2\le L(m)=tm+B.$$

For $48\le m\le128$, Cauchy–Schwarz gives $\langle u,v(S)\rangle^2\le m\sum_{x\in S}\langle u,x\rangle^2\le128m$ for every unit $u$. In the last step the squared projections sum to 256 on the whole cube by orthogonality, and the two members of each antipodal pair contribute equally. At $m=48$, $L(48)=32(2\sqrt3-1)>32\sqrt6=\sqrt{128\cdot48}$ since $7>4\sqrt3$. The slope of $L$ exceeds the slope $\sqrt{2/3}$ of the square root there and the square root is concave.

For $0\le m\le47$ we compute $F(m)=\max_{|S|=m}\|v(S)\|_2^2$ over **all** subsets of the eight-cube. Both methods below give the same table.

| Starting $m$ | Consecutive values of $F(m)$ |
| ---: | --- |
| 0 | 0, 8, 28, 56, 96, 136, 188, 248 |
| 8 | 320, 392, 456, 528, 608, 696, 796, 904 |
| 16 | 1024, 1096, 1180, 1272, 1376, 1488, 1608, 1720 |
| 24 | 1856, 1976, 2108, 2248, 2400, 2552, 2716, 2888 |
| 32 | 3072, 3144, 3228, 3320, 3424, 3528, 3644, 3768 |
| 40 | 3904, 4024, 4156, 4296, 4448, 4600, 4764, 4936 |

Comparing each entry with $L(m)^2$ proves the claim; the line touches the table at $m=16$ and $m=32$. One program squares and compares integers in $\mathbb Q(\sqrt3)$. The second uses rational bounds on $\sqrt3$, treating the contact at $m=32$ by exact squaring.

For a unit row $a$, apply the inequality to $S=\{x:\langle a,x\rangle>t\}$. Since $t>0$, this set is antipodal-free. We get
$$\sum_x(\langle a,x\rangle-t)_+=\langle a,v(S)\rangle-tm\le B.$$
By symmetry, $\mathbb E(|\langle a,X\rangle|-t)_+\le 2B/256=(2-\sqrt3)/4$. The pointwise inequality $\max_i z_i\le t+\sum_i(z_i-t)_+$ with $z_i=|\langle a_i,X\rangle|$ now gives the required upper bound. The rows may be arbitrarily dependent.

## Why the first enumeration is exhaustive

Represent a cube vertex by the bit mask of its negative signs. Maximize $\langle u,v(S)\rangle$ jointly over unit $u$ and sets of size $m$. This computes $\sqrt{F(m)}$ by Euclidean duality. By signed coordinate permutations we may suppose $0\le u_0\le\cdots\le u_7$. For such a direction select the $m$ highest scoring vertices, breaking ties by smaller integer mask.

Deleting a negative sign in bit zero or moving a negative sign from bit $j$ to a vacant bit $j-1$ weakly increases its score and strictly decreases its integer mask. Therefore a maximizing set exists which is closed under these moves. Enumerate just these sets. Starting with the empty set, append successively larger masks whose immediate predecessors have all been selected. Every generated set is closed, and every closed set occurs by appending its masks in increasing order. The recursion updates all eight coordinates of the sum at each step and stops at size 47. Extra closed sets that do not arise from a direction are still eligible cube subsets, so they preserve the exact maximum. [Order-ideal enumerator](../verification/ideals.py)

## Independent verification by splitting coordinate slices

For any subset of the $j$-cube, take the absolute values of its $j$ sum coordinates and sort them in decreasing order to form a *profile*. A profile $p$ dominates $q$ if every prefix sum of $p$ is at least the corresponding sum of $q$. Domination implies $\|p\|_2\ge\|q\|_2$: summation by parts against the nonincreasing nonnegative weights $q_i$ gives $\langle p,q\rangle\ge\langle q,q\rangle$, and Cauchy–Schwarz finishes the argument.

Split a subset into its last-coordinate slices of sizes $a,b$ with $a+b=m$. Independently signed permutations of the first $j-1$ axes in each slice let two feasible profiles $u,v$ be aligned, realizing the sorted profile of $(u+v,|a-b|)$. This aligned candidate dominates every unaligned sum: the sum of the $h$ largest absolute coordinates of a sum is at most the sum of the corresponding two top-$h$ sums by the triangle inequality. Replacing either input by a dominating profile therefore remains a valid upper envelope. Inserting the common extra coordinate $c=|a-b|$ preserves the order because a new top-$h$ sum is the maximum of the old top-$h$ sum and $c$ plus the old top-$(h-1)$ sum, with unavailable choices omitted.

At level zero both possible subset sizes have the empty profile. Induction now gives a finite list of attainable profiles dominating every feasible profile at each size. After each split discard dominated profiles. At the final level the largest squared norm among the aligned candidates is the exact maximum because every retained candidate is attainable. Sizes larger than 47 cannot contribute to a slice of total size at most 47. This algorithm uses neither an ordering of cube masks nor a closed-set assumption. As a control it also reproduces the centroid maxima over every one of the 65,536 subsets of the four-cube by direct enumeration. [Coordinate-slice verifier](../verification/slices.py)

## Attainment

Start with the four triples $(1,s_2,s_3)$ for $s_2,s_3\in\{-1,1\}$. Choose $k-4$ triples. Replace each chosen triple $p$ by $(p,1)$ and $(p,-1)$. Pad to dimension $d$ and normalize each row by the square root of its number of nonzero coordinates. Up to overall sign, each input agrees with exactly one of the original four triples. On its block the maximum is 2 if the triple was split, and $\sqrt3$ otherwise. Indeed only the matching triple can have three agreements up to sign. Every other triple has absolute dot product one in the first three coordinates and adding the fourth coordinate gives absolute dot product at most two before normalization.

Each block has probability $1/4$. Averaging gives the displayed formula exactly. The first program checks all 25 pairs $(k,d)$ and every input using twelve times the squared projection, which is integral for these rows. No assumptions about genericity, optimization convergence or ties enter the upper bound.

**Provenance.** Codex (OpenAI) derived the argument, wrote both arithmetic verifiers and ran them for the repository operator. The finite table is reproducible computation. Codex also formalized the full matrix theorem in Lean and checked the upper bound using a separate geometric computation. [Lean theorem](../lean/BadScience.lean) · [Replay instructions](../lean/README.md)
