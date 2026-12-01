# One source and eight isolates require at least 44 larger omissions

In a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source and exactly eight isolates, at least **44**
source-containing isolate traces of rank at least three are absent.
This is a written proof with exact finite replays.

Use the earlier height, incidence and frequency deductions
from the [budget-42 exclusion](forty-two-structure.md). In
particular there are at least four leaves and the source contains
one member for each present trace, including every trace of
rank seven and eight. Suppose at most 43 traces of rank at least
three are missing. Then at least (219-43=176) source-containing
members and at least that many avoiding members are required.

The [two-six reduction](forty-three-two-sixes.md) gives at most one
missing six. The [four-extension reductions](forty-three-projection-reductions.md)
give a present five over every present four, and a present four
over every pair. Every exceptional triple, whose four-extensions
are all absent, has a present five-extension. Thus the established
chain caps and score deductions apply, and it suffices to
enumerate the necessary four-hole masks and test the score and
join conditions on their exact five/six refinements.

## Exhaustive group ledger

The coarse list uses the exceptional-triple shadow lower bound,
the ordinary incidence constraints, and the weakest score bound.
Its fifth exception-count bucket designates any five and includes
all larger counts. For the first four counts, an exact bound on
the number of degree-five triples sharpens the required missing
triple incidences. Degree-four shadow incidences and the internal
versus external incidence at a missing six sharpen the possible
five counts. The staged Node list and independent arithmetic
enumerator agree on 49 coarse groups, and the new safe cuts
leave 36. The written arguments for ((2,14)) and ((2,15))
exclude those groups outright. The remaining exact projections
yield 28 empty lists and six nonempty lists containing 686 rows.
The [projection record](forty-three-projection-reductions.md)
describes the pinned sources, pruning and individual runs.

The checked ((3,16),(3,17)) and ((5,19)) capacity arguments
exclude 396 rows. They give at most 68 avoiding members for the
three-triple profiles and at most 48 for the five-triple equality
profile, both below 176. The final calculation below excludes the
other 290 rows.

## Final three nonempty groups

Use (L) for the number of leaves, (t) for the exceptional-triple
count, (e) for its missing part, (r) for the number of those
missing slices that repeat, and (b,c) for missing fives and sixes.
Each present exceptional triple costs at most two in the isolate
score. A missing nonrepeating slice contributes nonnegatively.
A repeated missing slice has at most (L+1) avoiding members and
therefore costs at most (2L). The full slice contributes at least
(8(L+1)). Hence the score obeys
[
  Sge 8+(8-2r)L-2(t-e)-2b-4c .
]
The exact graph check bounds (r), using a present five above
the union of two exceptional triples as a repeat obstruction.

For ((3,18)) and the ((4,18)) rows having (b=7,c=0), that
graph gives (rle3). The nine rows with four missing exceptional
triples and (b=7,c=0) have strictly positive score. The rest
force (r=3). Their remaining positive score above the required
full-slice contribution is at most two, so rank six and seven
are empty, the full slice has (L+1) members, and at most one
rank-five member can remain. The checker takes the exact
nonnegative slack from the displayed score bound for each (L),
enumerates every compatible repeat set, and counts allowed
low-rank avoiding slice capacities. A trace (Q) with
(Q
otsubseteq T) for a repeated triple (T) requires the
join (Qcup T). A source chain of length four over the join
forbids it, as does an unavailable positive rank or too many
distinct required rank-five slices. Two independent calculations
give the same chain lengths. The 189 finite-capacity rows allow
at most 68 avoiding members.

The other 92 rows have (t=e=r=4,b=4,c=0). Their four
exceptional triples are all three-subsets of the same four (U),
and the missing fives are the four five-extensions of (U).
Their score can be nonpositive only at equality, so all four
exceptional slices are full and the only avoiding members of
rank at least five are the required full-trace slice. The exact
outside-join conditions are those of the
[co-leaf argument](forty-one-omissions.md#the-remaining-four-triple-core).
It supplies a leaf present in at least half of each large slice.
At most eleven avoiding members can hurt that leaf's score,
so its total score is at least (176-11=165>0).

Thus every necessary group gives a contradiction. The first
unresolved omission count for this subcase is 44.

## Replay

From this directory:

```sh
python3 -B check-budget43-closure.py
```

It regenerates the arithmetic group lists, binds their coverage
against the pinned receipts, and runs the exact rank, shadow,
score and capacity checks on all retained rows. The expensive
projection commands and timeout checkpoints are recorded in the
[projection record](forty-three-projection-reductions.md).
The [closure receipt](budget43-closure.log) pins the final replay.

The independent Node search reproduced the C++ refinements byte
for byte for all three final groups ((3,18),(4,17),(4,18)).
The bounded Node cross-checks for ((3,17)) and ((3,16))
timed out. Their checked streaming projections and capacity
proofs are in the closure ledger. The
[Node receipt](budget43-final-node.log) records the exact
versions, raw and refined hashes, and the unsuccessful retries.
