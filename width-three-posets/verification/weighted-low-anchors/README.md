# Optimally weighting two fixed low anchors

A local sufficient test for a proposed low/high gap in the width-three
good-pair method. This strictly improves the equal-weight/repeated-anchor
budget at a specific cut. The rank and antitone-count inequalities have a
Lean proof. The reduction from posets to the rank and antitonicity
hypotheses is a written argument.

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
((p+q)\alpha\beta \le (\alpha+\beta)\max(p\alpha,q\beta))
for all natural deficits and weights. `weighted_deficit_attained`
checks equality at ((p,q)=(\beta,\alpha)).

`weighted_anchor_clipping` takes (0<U), (\alpha,\beta\le U), and
either (U-\alpha\le r, U\le s) or (U\le r, U-\beta\le s)
for the two low ranks (r,s). For head ranks (x,y) and head weights
(p,q), its head hypothesis is the denominator-cleared budget

    (alpha+beta) * (p*x+q*y) + 2*(p+q)*alpha*beta
      <= 2*(p+q)*(alpha+beta)*U.

At every natural clipping length (k) the conclusion is

    (alpha+beta) * (p*min(x,k)+q*min(y,k))
      <= 2*(p+q)*(beta*min(r,k)+alpha*min(s,k)).

`weighted_anchor_prefix_counts` assumes in addition an antitone sequence
of natural cut masses. It proves the same inequality with each clipped
rank replaced by its weighted prefix count. The source states all
hypotheses, including the base case of zero cuts. Interpreting the
inequality with normalized weights uses positive (p+q) and
(\alpha+\beta).

Run from this directory with Python 3 and Elan:

```sh
python3 check-lean.py /path/to/new-build-directory
```

The runner verifies the four source SHA-256 digests after restoring LF
line endings, pins Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and builds each module in
dependency order with warnings as errors. The final two theorems use
`propext` and `Quot.sound`. The [strict build log](lean-audit.log)
records all seven new axiom audits.

## Poset scope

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
