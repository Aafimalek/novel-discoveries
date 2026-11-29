# Ordinal block propagation with a nonchain low prefix

This is a written extension using checked single-target pooling,
fixed-weight comparison-count pooling, and the checked pairwise envelope
arithmetic. The new structural theorem is not Lean-checked and does not
settle unrestricted width three.

## One block: the credit of two prefix maxima

Take the usual good pair \(a,b\) in a finite poset: \(a\parallel b\), each
strict predecessor of \(a\) is strictly below \(b\), and
\(\Pr(a<b)\le1/2\) over uniform ambient linear extensions. Let \(S\) be
the exclusive branch \(\{b\}\cup(U(b)\setminus U(a))\), with \(U\) the
strict upset. All ranks below are one-based positions inside the full
\(S\), not ambient positions or positions from a reweighted sample.

Suppose \(S\) contains an ordinal initial segment followed by a block
of two rails, with any later blocks above this block. Let \(P_0\) be
this preceding initial segment, with \(H\ge2\) vertices, at most two
maximal elements, and no comparisons with \(a\) whose probability is
at least \(1/3\). Under a hypothesis that no comparison between \(a\)
and \(S\) is balanced, call such vertices low, and call vertices of
probability \(>2/3\) high. The maximal elements of \(P_0\) are fixed
labels \(q_1,q_2\), repeating its unique maximum if necessary; every
point of \(P_0\) is below or equal to one of them. Put
\[
 d_s=|\{z\in P_0:z\le q_s\}|,\qquad
 \Gamma=\max\{H+\min(d_1,d_2),\;2\max(d_1,d_2)\}.
\]
There is a pair of fixed low anchors in \(P_0\) whose rank sum in every
induced order is at least \(\Gamma\). Namely, the last prefix vertex
in each order is one of its maxima, hence is at rank \(H\), and each
maximum has rank at least its own \(d_s\). Taking both gives the first
bound; taking two copies of a maximum with largest \(d_s\) gives the
second bound. In either case choose the pair before quantifying over
rankings. In particular \(\Gamma\ge H+1\). This argument does not need
a terminal singleton, a chain prefix, or a probabilistic assumption
about the relative prefix order.

For the current block write its rails as \(x_0<\cdots<x_{r-1}\) and
\(y_0<\cdots<y_{t-1}\), with either rail allowed to be empty. Use the
first strict cross-successor index \(u_i\) of \(x_i\) on Y, or \(t\) if
none exists, and \(v_j\) of \(y_j\) on X, or \(r\). At an incomparable
cross pair put
\[
 A=u_i-j,\qquad B=v_j-i,\qquad M=\max\{\min(i,j),|i-j|\}, \qquad
 s_{ij}=
 \begin{cases}
 \Gamma-H-1,&i=j=0,\\
 H-1+M,&i+j>0 .
 \end{cases}
\]
Incomparability makes \(A,B\) positive. Safe *upper* cutoffs instead
of the first successors also work whenever all opposing labels at or
beyond those cutoffs are strict successors.

**Propagating block lemma.** If
\[
                         AB\le s_{ij}(A+B)                       \tag{*}
\]
for every incomparable cross pair in the block, then in the stated
no-balance situation every point of this block is low. This conclusion
does **not** assume that the block contains the maximal elements of
the full branch.

**Proof.** If at least one rail has a high, let \(i,j\) be their initial
low-prefix lengths (the entire length on a rail that is all low).
Let \(C=H+i+j+1\).

* If both \(i,j\) are positive, choose the last low on each rail. In
  every ranking the earlier anchor has rank at least \(H+\min(i,j)\),
  while the later one has rank at least \(H+i+j\), because both low
  prefixes have appeared. Alternatively repeat the last low on the
  longer prefix: this gives \(2(H+\max(i,j))\). Choose whichever
  numerical bound is larger. Their maximum is \(2H+i+j+M\).
* If exactly one \(i,j\) is positive, repeat the last low on that
  rail. Here \(\min(i,j)=0\), so the resulting lower bound is again
  \(2H+i+j+M\).
* If \(i=j=0\), select the fixed preceding maxima pair with bound
  \(\Gamma\) as above.

In all cases the anchors are low and their rank sum is at least
\(C+s_{ij}\), with \(s_{ij}\ge0\). If exactly one high head exists,
only the common \(H\) vertices and the two low prefixes can occur
before it. Its rank is at most \(C\); single-target rank pooling
contradicts high status. If both heads exist but are comparable, the
earlier head in the poset always has the same bound and the same
contradiction. Thus the remaining heads are incomparable.

In every order the earlier head has rank at most \(C\). The finite
gate bounds give \(\rho(x_i)\le C+A\) and \(\rho(y_j)\le C+B\).
Use the fixed transposed weights \((B,A)\), so either late-head case
has weighted sum at most \((A+B)C+AB\). By (*) this is at most
\((A+B)(C+s_{ij})\), hence at most the weighted budget of the two
low anchors. Checked weighted count pooling then contradicts both
heads lying strictly above \(2/3\) while the two anchors lie strictly
below \(1/3\). Every order here is an actual restriction of a full
ranking; the prefix or block law is never assumed independent of
the cut. The \((0,0)\) case also covers one all-low *empty* rail and
a first high of the other rail. Empty blocks are vacuous. ∎

## Stacking blocks and finishing

Start \(S\) with an ordinal chain of at least two vertices beginning at
\(b\), then a finite ordinal sequence of blocks, each partitionable
into two increasing rails, with any additional cross relations
inside each block. Ignore empty blocks. Assume (*) block by block,
recomputing \(H,d_1,d_2\) on the whole preceding prefix, not just on
the previous block. Under no balance \(b\) is low, and successive fixed
ranks on the initial chain make each point low by repeated-anchor
pooling (\(k\le2(k-1)\) for \(k\ge2\)). The propagation lemma applies
successively, since earlier blocks are then all low. The preceding
prefix always has at most two maxima: they are in its last nonempty
block (or in the initial chain). Eventually all of \(S\) is low.

The at most two maximal labels of the full branch dominate \(S\).
The events that \(a\) precedes one of them, or that all of \(S\)
precedes \(a\), cover the whole population of rankings. Use the
checked final-cut bound \(\Pr(S<a)\le\Pr(a<b)<1/3\). The resulting
sum of at most three probabilities is strictly less than one, a
contradiction. Therefore some label of \(S\) is balanced with \(a\).

## A separation example with a terminal double layer

Take \(b<q\), then two ordinal two-element antichain layers \(L_1,L_2\),
then a tail with equal-length rails, of any common length \(n\ge9\).
Inside that tail use the two constant offset-eight gates wherever
defined. Their exact cross closure has \(x_i<y_j\) iff \(j\ge i+8\),
and \(y_j<x_i\) iff \(i\ge j+8\): a cross path needs a first cross edge
advancing index by eight, and a direct gate followed by the target
rail attains every larger gap.

The two layers are low under no balance, independently of what follows.
The first layer ranks are 3 and 4, at most twice the low rank 2.
The second layer ranks are 5 and 6, at most the sum 7 of the two first
layer ranks; apply checked single-target pooling to each. The preceding
prefix for the tail now has \(H=6\), two terminal maxima with
\(d_1=d_2=5\), and \(\Gamma=11\). Thus its zero-head slack is
\(11-6-1=4\); every positive-index slack is at least \(6\).
For incomparable tail heads the effective increments satisfy
\(A+B\le16\), since \(A\le8+i-j\), \(B\le8+j-i\). Then
\(4AB\le(A+B)^2\le16(A+B)\), proving (*) for every pair.

The earlier chain-prefix pairwise-budget test does not cover
this branch: the longest eligible common chain prefix is \(b,q\)
of length two, because already \(L_1\) has two minimal vertices
after it. A two-rail partition of the rest must put one point
from each double layer on each rail. The tail's diagonal and
adjacent cross incomparability edges make its incomparability
graph connected; hence its two-tail-rail coloring is unique up
to swapping. Thus the original two tail minima have indices
\(i=j=2\) in any earlier chain-prefix presentation, with effective
increments \(A=B=8\). The old slack is \(2-1+M=3\), and
\(64>3\cdot16\). The earlier fixed-offset product cap fails as
well: from these same minima its uniform offsets must each be
at least eight. With \(h=2\) their product exceeds their sum.
The separation is between specific sufficient tests on this
good pair and branch, not a priority claim or a claim that no
other balancing theorem applies.

Adjoining an isolated \(a\) realizes the shape in width exactly
three and gives \(\Pr(a<b)=1/(7+2n)\). The result itself does
not require isolation. No concrete example or new ordinal
block theorem in this note has been checked in Lean.
