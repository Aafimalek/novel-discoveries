# Optimally weighting two fixed low anchors

A local sufficient test for a proposed low/high gap in the width-three
good-pair method. This strictly improves the equal-weight/repeated-anchor
budget at a specific cut. The anchor rank and comparison-count
inequalities have a Lean proof. The head gate bounds and the propagation
through every cut of the branch are now Lean-checked in
[weighted-block-propagation](../weighted-block-propagation/README.md). That
directory also derives cut certificates symbolically from the written scalar
block condition. The clipped optimal-weight test of this note has no symbolic
block form yet; there it is checked cut by cut.

Use the good pair, exclusive branch S, and ordinal two-rail block of the
[downset criterion](../ordinal-downset-credit/README.md). In a hypothetical
no-balance case, let D be the candidate ideal of low labels before the two
incomparable heads x and y. A low label has probability <1/3 of following
the distinguished element a; a high label has probability >2/3.
Write U=|D|, C=U+1 and retain the previous positive gate increments A,B.
Let u,v be the two incomparable maxima of D, with inclusive downset sizes
d_u,d_v. Put

    alpha = U-d_u,   beta = U-d_v,
    lambda = beta/(alpha+beta),   M = U-alpha*beta/(alpha+beta).

For any head weights summing to one, write H for a uniform upper bound
on the weighted head rank in each branch order. A sufficient condition
to reject this proposed low/high gap is **H ≤ 2M**. The transposed gate
weights (B,A)/(A+B) give H=C+AB/(A+B).

## Exact anchor budget

Both anchor downsets are subsets of D and cover it. If u precedes v in
the branch order, then u has rank at least d_u and v has rank at least U.
In the opposite order, v has rank at least d_v and u at least U. These
bounds remain true with every rank clipped at U. Thus the continuous
weight lambda on u and 1-lambda on v gives a clipped lower bound of M for
their weighted average rank, in either order. Both extreme rank pairs
can occur: put the earlier anchor's downset first, then finish D at the
other anchor, then extend the rest. The smaller guaranteed average for
an arbitrary weight z on u is U-max(z*alpha,(1-z)*beta), so lambda is
optimal for this fixed anchor pair. Every other low label lies below
one of the maxima, so moving an anchor's weight to a dominating
maximum can only help. The unique-maximum case still uses the old
repeated anchor and needs no new formula.

## Passing from ranks to probabilities

Clipping is essential; a rank-sum comparison with arbitrary weights does
not by itself justify the probability comparison. Here the special
anchor budget does. We have alpha+beta ≤ U by the union formula, and
alpha*beta/(alpha+beta) ≤ (alpha+beta)/4. In particular 2M≥U.

Fix an induced branch order. By the good-pair swap injection, the
conditional masses q_i of cuts (i branch labels before a) are antitone.
Decomposing an antitone sequence as a nonnegative combination of initial
interval indicators gives the prefix-count functions min(r,k) for
one-based branch rank r and positive interval length k. Equivalently,
the coefficient of min(r,k) is q_(k-1)-q_k with the masses extended by
zero past the last cut. Thus it suffices to verify each clipped
inequality separately.

- For k≤U, each low rank r satisfies
  min(r,k) ≥ (k/U) min(r,U). The weighted low sum is at least kM/U.
  The normalized weighted head sum is at most k, hence at most
  twice the weighted low sum.
- For k≥U, the weighted low sum is at least M. The weighted head
  sum is at most H≤2M.

Sum these inequalities over the intervals and over the branch orders.
A convex average of the two high probabilities is then at most twice
the convex average of the two low probabilities. This contradicts the
strict thresholds 2/3 and 1/3, so that proposed gap cannot occur.

## Lean statements and replay

`weighted_deficit_optimum` proves
\((p+q)\alpha\beta \le (\alpha+\beta)\max(p\alpha,q\beta)\)
for all natural deficits and weights. `weighted_deficit_attained`
checks equality at \((p,q)=(\beta,\alpha)\).

`weighted_anchor_clipping` takes \(0<U\), \(\alpha,\beta\le U\), and
either \(U-\alpha\le r, U\le s\) or \(U\le r, U-\beta\le s\)
for the two low ranks \(r,s\). For head ranks \(x,y\) and head weights
\(p,q\), its head hypothesis is the denominator-cleared budget

    (alpha+beta) * (p*x+q*y) + 2*(p+q)*alpha*beta
      <= 2*(p+q)*(alpha+beta)*U.

At every natural clipping length \(k\) the conclusion is

    (alpha+beta) * (p*min(x,k)+q*min(y,k))
      <= 2*(p+q)*(beta*min(r,k)+alpha*min(s,k)).

`weighted_anchor_prefix_counts` assumes in addition an antitone sequence
of natural cut masses. It proves the same inequality with each clipped
rank replaced by its weighted prefix count. The source states all
hypotheses, including the base case of zero cuts. Interpreting the
inequality with normalized weights uses positive \(p+q\) and
\(\alpha+\beta\).

`weighted_fiber_gap_impossible` takes a finite list of restricted order
fibers, with per-fiber cut bins and ranks of the same four labels.
Assume the bins are antitone and both rank hypotheses of
`weighted_anchor_clipping` hold on every fiber with the same positive
total head and anchor weights. If \(T\) is the sum of the bin sizes and
\(X,Y,R,S\) are the four pooled prefix counts, the theorem forbids
\(2T<3X, 2T<3Y, 3R<T, 3S<T\) simultaneously. The fiber sizes may vary
and the fiberwise maps may be arbitrary.

Run from this directory with Python 3 and Elan:

```sh
python3 check-lean.py /path/to/new-build-directory
```

The runner verifies the five source SHA-256 digests after restoring LF
line endings, pins Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and builds each module in
dependency order with warnings as errors. The final three theorems use
`propext` and `Quot.sound`. The [strict build log](lean-audit.log)
records all ten new axiom audits.

## Poset scope

`weightedRankingGap_impossible` applies the same threshold contradiction
to the actual finite-poset `Ranking P n` type. All four labels must
belong to the exclusive branch, and `b ≤ a` is excluded. Every strict
predecessor of `a` must strictly precede `b`. Assume the two rank
hypotheses on every full ranking. The proof invokes the finite-poset
swap injection to make the cut bins antitone on each fixed
four-position class, then sums over all such classes. The two audited
endpoints are `weightedComparisonCount_of_anchor_budget` and
`weightedRankingGap_impossible`.

Use a clean Linux build with the pinned compiled Mathlib and package
paths exported as `LEAN_PATH` and the pinned Lean on `PATH` or given by
`LEAN_BIN`. Run from this directory:

```sh
bash check-poset.sh /path/to/new-build-directory /path/to/mathlib
```

The [poset build log](poset-audit.log) reports the theorem axiom audits.
The new modules build with warnings as errors. Two older archived
prerequisites emit style warnings on the pinned toolchain.
The head gate estimates and the full propagation through all cuts are
Lean-checked in [weighted-block-propagation](../weighted-block-propagation/README.md),
which also replays the 77-cut example below in the kernel.

### Static anchor downsets

`weightedAnchorRanks_of_downsets` discharges the ordered anchor-rank
hypothesis for every `Ranking P n`. Here `pooledLower a b z` is the
inclusive downset of \(z\) within the exclusive branch. Suppose the union
of the two downsets has size \(U\), and the two downsets have sizes
\(U-\alpha\) and \(U-\beta\). If \(u\) ranks earlier, the proof counts
its own downset up to its position and the entire union up to \(v\)'s
position. The reverse rank order gives the symmetric bound. The exact
Lean hypotheses state the deficit equalities without subtraction.

Reuse the directory produced by the pinned poset replay above, with the
same `LEAN_BIN` and `LEAN_PATH` values, and build the new module in a
fresh directory:

```sh
bash check-anchor-ranks.sh /path/to/checked-poset-build /path/to/new-anchor-build
```

The [targeted build log](anchor-ranks-audit.log) records the theorem axiom
audit. The script verifies the source digests for this module and the
checked poset bridge. To apply the lemma to a concrete cut, identify its
low ideal with the union and check the cardinalities and head budget.

This is a local replacement for the two-incomparable-head check in
ordinal propagation. It does not remove the need to check other
candidate cuts or the initial and final steps.

## Exact separation at one cut

Use a two-element ordinal chain prefix followed by disjoint rails of
lengths 9 and 10. The proposed low ideal includes the first 2 and 3
rail vertices. The last low vertices of the rails have d_u=4 and d_v=5,
so U=7 and C=8. Both gate increments are 7. The tight head envelope is
23/2; equal weighting of the two low anchors gives credit 11, already
better than repeating either one. The new credit is 58/5>23/2, and
the weights are 2/5 and 3/5.

Run `python3 replay.py`. It enumerates all 92,378 branch interleavings
and checks every clipping length on the 322 distinct position tuples,
as well as both exact numerical extrema. Adjoining an isolated a
realizes the branch in width exactly three. The separation compares
the rules at this one putative cut; it does not assert that the older
methods fail to find a balanced pair in this poset.

## A separating whole branch

Let a good pair \(a,b\) have exclusive branch \(S\) consisting of the
chain \(b<p\) followed ordinally by two rails of length 11. In the block,
add \(x_0<y_2\), \(x_1<y_3\), and \(y_2<x_2\), then take transitive
closure. Under these hypotheses some \(z\in S\) is balanced with \(a\).
The example is realizable in width three by adjoining an isolated \(a\),
which gives \(\Pr(a<b)=1/25\).

The initial chain, one-head/comparable-head, and final-cut steps are
those of the [ordinal propagation proof](../lean-ordinal-prefix-credit/ordinal-block-credit.md).
At each of the 77 incomparable candidate cuts, use the two weighted
maxima or repeat the unique maximum. The replay checks each head bound
and anchor credit by optimizing exact linear rank objectives over all
218,790 branch extensions with a dynamic program on order ideals.
At the cut just before \(x_2,y_3\), the ideal has size 7 and its two
maxima have downset sizes 4 and 6. The transposed head weights are
\((9,8)/17\), giving head bound \(208/17\). The low weights \((1,3)/4\)
give doubled credit \(25/2\). Every weighted cut passes.

The older fixed equal/repeated-anchor test fails at that cut. Every low
anchor is dominated by \(x_1\) or \(y_2\), so only their pairs are needed.
For each pair, the replay gives two linear extensions with the same
anchor rank sum (8, 11, or 12 according to the pair) and head ranks
\((8,17)\) and \((16,8)\). Any fixed convex head weighting has value at
least \(208/17\) in one of those extensions. This also excludes the
unclipped joint rank comparison with that anchor rule at this cut.

Run `python3 whole-branch.py` from this directory. The input rails and
cross relations are in the script, and it pins the rank DP source by
SHA-256. The [replay log](whole-branch.log) records the exact margins.
This whole-branch application uses a written structural proof and exact
computation. The Lean modules above prove its weighted count inequality.
