# Seven isolates require at least eight larger omissions

In the [one-source setup](../README.md), suppose a weak ground-minimal
counterexample of height at most six has exactly seven isolates and one forcing
source. Write (Lge5) for its leaf count, (P) for its source-containing
traces and (b_T) for its exact source-avoiding slice sizes. Then at least
eight traces of rank at least three are absent from (P).

This is a written exclusion of budgets six and seven, using the existing
reduction and the argument below. The supporting comparable-slice and
four-extension join lemmas have their own Lean replay. The omission bound
itself is written.

## Chain and score bounds

Suppose at most seven larger traces are absent. Let (a,d) be the numbers
of missing fours and triples. A missing four contains at least three missing
triples, since two present triples would join to that four. Three distinct
missing fours would require at least six missing triples: their sets of
three missing witnesses intersect pairwise in at most one trace. That
would cost at least nine omissions. Hence (ale2). A missing five
would force four omitted fours in it, so all fives are present. The
co-isolate maxima supply the sixes and top.

Every triple has a present four extension and has a four-member present
chain strictly above it. Its avoiding slice thus has size at most
(L+1), or at most one when the triple is present. Except for a possible
pair (U) with all five triple extensions omitted, every lower trace has
a present triple extension. There is at most one such pair, since any
two distinct pairs share at most one triple extension and would cost at
least nine omissions. A nonextending singleton or empty trace would force
two different nonextending pairs. Consequently all other lower traces
have nonnegative score contribution by the cancellation in the
[five-omission proof](five-omissions.md).

Let (s) be the number of present triples with a nonempty avoiding
slice, and (r) the number of distinct six-set unions of disjoint pairs
of these triples. The present triples cost (s) and their distinct
six-set unions contribute at least (5r). In fact
(s-5rle15). For (sle15) this is immediate. For (16le sle19)
the cyclic-order intersecting bound from the five-omission proof gives
(rge1). For (sge20), the four-regular disjointness graph gives
(10rge4s-70), so (s-5rle35-sle15).

## Ordinary lower traces

Suppose there is no exceptional pair. Count only the (t) missing
triples whose avoiding slice repeats. Each contributes at least (-L),
while the other missing triples contribute nonnegatively. Before using
any four- or five-set unions in (B), the score satisfies
[
S ge 7(L+1)-Lt-a-15 = (7-t)L-a-8.
]

If (tle4), the right side is positive. If (t=5) and (ale1), it
is also positive. At (t=5,a=2), all omitted triples repeat. Two of
the missing triples in either missing four then give that four as an
avoiding union, adding at least one to the displayed bound, which was
already nonnegative.

Two distinct repeat triples with intersection size two must have an
omitted four as their union. Indeed, a repeat slice has a comparable
avoiding pair by union closure. Joining its upper member to a member
of the other slice gives a three-member avoiding chain. If the union
four is present, its chain of ranks four, five, six and seven above
the join yields a forbidden seven-member chain.

If (t=6), then (ale1). Choose a four-set (A) containing all
possible rank-four unions of repeat triples. When (a=1) use the
missing four. When (a=0) take any four-set. There are two distinct
rank-five unions among the repeat triples. To see this, if there are
none, a triple outside (A) must be disjoint from all five other
triples, which cannot fit in its four-point complement. If there is
exactly one rank-five union (V), every repeat triple outside (A)
must lie in (V), since a triple outside both sets would again have
to be disjoint from all the others. There are at least two outside
(A). They have union (V) because they cannot intersect in two
points. Any repeat triple outside (V) must be disjoint from both
of them, and would have to lie in the two-point complement of (V).
So all six lie in (V). One outside (A) meets every other in one
point, so those five must have pairwise distinct two-point complements
in (V) disjoint from its own complement. Only three such complements
are available. This proves the claim. The two rank-five unions add
at least six to (L-a-8), which makes the score positive.

If (t=7), all fours are present. The repeat triples intersect pairwise
in at most one point. A triple has at most one disjoint neighbor among
them, since two distinct triples in a four-point complement intersect
in two points. And a five-set contains at most two members of this
packing: complements of its contained triples are two-sets that must
be pairwise disjoint. Thus at least (inom72-3=18) intersecting
pairs give distinct rank-five unions. Their contribution exceeds the
remaining deficit of eight. All rank-five improvements are separate
from the rank-six contribution already counted.

## A unique exceptional pair

If there is an exceptional pair (U), the five triples above it are
missing. If any four is missing, it needs three missing triples and
at most two can be among the five above (U). Then (dge6), hence
(ale1).

If the exact (U)-slice repeats, (U) is omitted, since otherwise
the present chain from (U) through ranks four to seven would cap that
slice at one. Its score cost is at most (3L). No avoiding slice of a
triple (U+i) can then occur, by the comparable-pair join argument
and a four-member present chain strictly above (U+i). The at most
two missing triples outside the pair-star cost at most (2L).

If the (U)-slice does not repeat, its score cost is at most three.
There can be at most one repeated (U+i) when (a=0), and at most two
when (a=1). In the second case every pair of repeated star triples
must have the unique missing four as its union. When (a=1) there is
at most one missing triple outside the star, so the combined cost
of (U) and all missing triples is at most (3+3L) in either case.
In all situations it is at most (5L). Thus
[
S ge 7(L+1)-5L-a-15 ge 2L-9 > 0.
]

The positive score contradicts the weak frequency inequalities. This
proves the stated omission bound. The first unexcluded budget is eight.

## Replay

Run `python3 replay-seven.py` from this directory. It independently
checks the small cyclic graph and the repeat-packing and score bounds
with exact integers. The written proof above establishes the reductions.

The separate `FranklComparableSliceJoin.lean` theorems use the exact
union-closure and no-seven-chain assumptions from the forcing-fiber
setup. The first turns distinct equal-trace members into a strict
comparable pair in that trace. The second prohibits a join of the
pair's upper member and an avoiding member with a new trace element,
when their union lies below a four-member source chain. It requires
the distinguished source to lie in the chain bottom and to be absent
from the two joined members. The ordinary proof of the omission bound
uses these facts along with the trace link and score counting.

With the pinned Mathlib dependency paths on the existing `LEAN_PATH`,
run from the project root:

```sh
SRC="$(pwd)/lean/FranklComparableSliceJoin.lean"
OUT="$(mktemp -d)"
cp "$SRC" "$OUT/"
timeout 90 lean -j1 -M2450 -DwarningAsError=true -R "$OUT" \
  -o "$OUT/FranklComparableSliceJoin.olean" "$OUT/FranklComparableSliceJoin.lean"
```

The clean replay used Lean 4.36.0 at revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both theorem audits list
`propext`, `Classical.choice`, and `Quot.sound`.
