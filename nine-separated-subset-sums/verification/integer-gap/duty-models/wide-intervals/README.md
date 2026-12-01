# Ordered triple intervals for the wide branch

This written reduction applies to the 244 pinned wide models below
150. It is an exact way to organize their separation constraints.
The replay uses integer arithmetic and the existing independent
certificate checker.

## Statement

Let (X=x_8), (e=x_8-x_7), and (x_9=X+1). Assume
(148le Xle149) and (4le ele61). Every wide model implies
these inequalities from its original rows. Fix a nonzero
(ain{-1,0,1}^6) whose first nonzero entry is positive and put
(L=acdot(x_1,ldots,x_6)). For a terminal sign tuple
((q,r,d)in{-1,0,1}^3) put (k=q+r+d). The corresponding
separation constraint is
[
        |L+kX-qe+d|ge1.
]
For each pair ((k,q)), let (m) and (M) be the least and
greatest attainable (d). Then all constraints for this pair
are equivalent to omitting the open interval
[
       igl(-1-kX+qe-M, 1-kX+qe-migr)
]
from the allowed values of (L).

The attainable (d)'s are consecutive integers, since
(rin{-1,0,1}) and (r+d=k-q). At consecutive offsets the
open unit neighborhoods overlap, giving exactly the stated
interval. The 15 clusters are ordered by increasing (k), then
decreasing (q). Across successive clusters with the same (k)
the next offset starts at least 3 higher than the preceding
maximum. Across distinct (k)'s that difference is at least 24.
The finite check evaluates the extrema of the affine offset
differences at the four corners of the stated ((X,e)) rectangle.
Consequently the forbidden intervals are disjoint and the
allowed values form 16 closed slabs or half-lines, with endpoints
given by the adjacent extreme forms. The slabs are stated in
reverse order of the offsets.

There are 364 nonzero normalized prefixes. The remaining 13
normalized signed forms have zero prefix and are automatically
separated by the wide domain bounds and (x_9=X+1). Thus these
groups recover all 9,841 original raw forms. One can branch on all
15 intervals for a prefix, or limit a step to the clusters for a
fixed (k). The latter option gives 2,548 groups and at most four
slabs per group.

## Ordinary certificate representation

A grouping can be expanded in the existing `sep` receipt format
without a new checker rule. For the current cluster, test the raw
form with least offset first. Its positive branch is one allowed
slab, including any upper bound imposed by the preceding cluster.
On its negative branch, test the form with greatest offset. A
negative decision there proceeds to the next cluster. When the
cluster has one form the first decision suffices.

The interior branch has a negative decision on the least-offset
form and a positive decision on the greatest. When the extremes
differ by one in (d), these two signed rows plus the original
(x_9-x_8le1) row, each with multiplier one, sum to (0le-1).
Indeed the first two rows have coefficient sum equal to
(-(x_9-x_8)). If the extremes differ by two, split on the middle
form. Each choice creates one of the same adjacent contradictions.
Every Farkas row is an original source row or a separation row
already on the path. Therefore this branching representation can
be inserted at a pending node in an ordinary `sep` receipt.
A prefix with positive first nonzero coordinate keeps all its raw
terminal variants normalized.

The replay builds one full 15-cluster split for the prefix
((1,-1,1,1,1,1)) in each W039 wide branch. It checks that the
ordinary paths describe precisely the 16 slabs. The independent
checker accepts each partial tree with 27 separation nodes,
12 exact Farkas leaves and 16 open children. It rejects each
control after a necessary equality row is removed. These
checkpoints establish the encoding with ordinary receipts.
Each control leaves its 16 slabs open.

## Replay

Use plain CPython with the pinned regenerated `duty-models.json`
whose SHA-256 is
`c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c`.
From this directory, set `WORK` to an existing scratch directory.

```sh
python3 -B replay.py "$WORK/duty-models.json" --scratch "$WORK"
```

The [receipt](replay.log) records exact source, input, and proof hashes.

The archived reflected-wide proof also gives the stronger affine
bound (4ele X-131) for the low band. For example it reduces
the upper bound on (e) to (4.25) at (X=148). The present
construction uses the original pinned rows. A future search
can add that separate written lemma with explicit provenance.
[Reflected-wide proof and replay](../../../rank-cuts-below-150/reflected-wide-bands/README.md)
