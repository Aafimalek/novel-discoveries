# One source and eight isolates require at least 42 larger omissions

In a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source and exactly eight isolates, at least 42
source-containing isolate traces of size at least three are absent.
This is a written proof with exact finite replays. The separate
Lean join lemmas verify the equal-trace chain obstruction used here.

Assume at most 41 missing traces of ranks at least three and use the
[structural reductions](forty-one-structure.md). Write \(\mathcal P\)
for the source-containing members, \(P\) for their isolate traces,
\(B\) for the source-avoiding members, \(b_T\) for an exact \(B\)-slice
size, and \((d,a,b,c)\) for the omission counts at ranks 3–6.
Let \(L\ge4\) be the number of leaves. Every member of
\(\mathcal P\) contains all leaves, and there is one member per
\(P\)-trace. Thus \(|\mathcal P|\ge 219-41=178\), and the weak
source inequality requires \(|B|\ge|\mathcal P|\).

## Finite reduction

There is at most one missing six. A present four extends to a
present five and then to a present six. An exceptional triple
\(T\) has all five four-extensions missing. If its ten five-extensions
were all missing, each would force at least two other fours
missing, and those fours are distinct across the ten fives. This
gives at least twenty missing fours. They need at least twelve missing triples
by \(3a\le5d\), so the budget would be exceeded. The exceptional
triple therefore has a four-member \(P\)-chain above it beginning at
rank five. Each nonexceptional triple has a five-member chain
above it beginning at rank four. Every trace of size at most two
extends to a nonexceptional triple: extend it to a pair, take a
present four containing that pair using the reduction for pair
stars, and choose an intervening triple.

These chains make each score contribution below rank three and
at each nonexceptional triple nonnegative. If the trace is present,
prepend it to its chain, giving the \(b_T=0\) cap. If it is missing,
the four upper ranks and a present four give a chain of length at
least five, so \(b_T\le1\) cancels the omission. Each exceptional
triple has \(b_T\le L+1\) and counts at worst \(-2L\) if missing
and repeated, or \(-2\) otherwise.

Put an edge between exceptional triples whenever a present five
contains their union. The five extends through ranks six, seven,
and eight, so two repeated slices on that edge violate the join
obstruction. Thus if there are \(t\) exceptional triples and an upper
bound \(\alpha\le4\) on the number of repeated missing ones, then
\[
 S\ \ge\ 8+(8-2\alpha)L-2(t-\alpha)-2b-4c
 \ \ge\ 40-6\alpha-2t-2b-4c.
\]
When \(\alpha>4\) the replay retains the row.

The first program reuses the [40-budget](forty-omissions.md)
enumeration of four-hole masks. The essential necessary
conditions are \(3a\le5d\), \(b\le a\), and, if \(c=1\),
\(a,d\ge10, b\ge5\). At a fixed \(a,d\), the sum of the
\(d\) largest triple degrees into the mask must be at least
\(3a\). The chosen triples' full shadows must be in the mask.
For fewer than five exceptions it uses the exact exception count
and the preceding bound initially with \(\alpha\) at most the
number of missing exceptions. For at least five exceptions it
designates any five, keeping every larger count represented.
A designated triple can be relabelled to the first triple, and
the remaining stabilizer permutations preserve all completion
tests. The first graph check only uses edges guaranteed by the
number and eligibility of the missing fives. Relaxed cases are
retained when there is ambiguity about the five holes.

The resulting 43 groups give 15,260 graph-tested scenarios.
Of 382 projected cases passed to the second program, 229 choices
remain after explicitly selecting the exact missing fives and six.
The Python refinement independently recomputes the shadows and
eligible fives for each projected record. A missing five must have
at least four missing immediate subtraces and a missing six must
have at least five missing immediately below it. It tests every
choice obeying those bounds, now evaluating the graph using all
present fives, including rank-five joins. Thirteen choices remain.

## Six masks with three repeated triples

Twelve rows correspond to six masks, each with
\((d,a,b,c)=(16,16,7,1)\) or \((17,16,7,1)\). The three
exceptional triples are missing. Their slice sums must satisfy
\(\sum_T b_T\ge4L-2\), since their score and the forced high
contribution give
\[
 S\ge 8L-4-2\sum_T b_T.
\]
Since each slice has at most \(L+1\) members, \(L\le5\). All
three slices repeat: otherwise their sum is at most \(2L+3\),
which is less than \(4L-2\) for \(L=4,5\). After accounting
for the required full-trace members, the remaining positive
contribution at ranks five and higher is at most \(10-2L\).
So the full slice has exactly \(L+1\) members, the rank-six
and rank-seven slices are empty, and the number of rank-five
members is at most \(\lfloor(10-2L)/2\rfloor\).

For any potentially occupied trace \(Q\) of rank at most four,
joining with the upper member of a comparable pair in each
exceptional slice \(T\) for which \(Q\nsubseteq T\) forces an
avoiding chain with join trace \(T\cup Q\). If any such join
has a present four-member \(P\)-chain above it, or has an
unavailable rank, eliminate \(Q\). Also eliminate it if distinct
required rank-five join traces exceed the global rank-five
capacity. For every other \(Q\), use the chain-length slice cap
or the trivial \(2^L\) cap. The last replay uses **only** known
present traces of rank at least four in these chain computations,
so the same caps apply for both possible triple counts. It bounds
\(|B|\) by 53 for \(L=4\) and 68 for \(L=5\), each less than
178.

## The remaining four-triple core

The last row has \((d,a,b,c)=(20,17,4,0)\). The four
exceptional triples are exactly the triples of one four-set
\(U\), all are missing, and the four omitted fives are exactly
the five-extensions of \(U\). The lower score bound in this row is
\[
 S\ge 8(L+1)-2\sum_{T\in\binom U3} b_T\ge 0 .
\]
Equality is necessary. Every exceptional slice has size \(L+1\).
Beyond rank four, the only avoiding members are the \(L+1\)
required full-trace members.

Suppose a non-full avoiding member has a trace \(Q\nsubseteq U\).
It has rank at most four. Join it with the upper member of a
comparable pair in an exceptional slice \(T\). The joined trace
contains a new point outside \(U\). If it has rank at least five
it belongs to an unavailable rank (the rank is at most seven).
If its rank is four, at most one of its five-extensions contains
\(U\), so a present five extends it and contradicts the
three-member avoiding chain. Thus all non-full avoiding traces
are within \(U\).

Let \(D\) be the leaf set. Every exceptional slice of size
\(L+1\) consists of its maximum with all leaves, and all L
subsets obtained by omitting one leaf. Indeed its proper members
omit disjoint nonempty parts of the maximum, since the slice is
union closed and has height at most two. There are L such
members and only L leaves, so the parts are all singletons and
cover D. Taking unions of members from two different exceptional
slices supplies the same full-leaf member and all co-leaf members
in the \(U\)-slice.

The \(U\)-slice has height at most three because present
ranks six, seven, and eight form a chain above it. No two
distinct members of the slice can omit the same two leaves.
If they did, their omitted leaf sets would have intersection
of size at least two, and that intersection would be proper in
one of them. The union of the members omits exactly the
intersection. Start with the member omitting the larger set,
then take the union, then a co-leaf member omitting one leaf in
the intersection, and then the full-leaf member. This would
give four members in a strict chain inside the slice.

For any two leaves, the sum of their omission counts within
the \(U\)-slice is therefore at most the slice size: the
full-leaf member contributes zero and at most one member
contributes twice. At least one leaf \(\ell\) in the pair is
present in at least half the members of the \(U\)-slice. The
four exceptional slices also contain \(\ell\) in at least half
their members, as does the full-trace slice, which consists of its
required top and co-leaf members. All other avoiding traces have
rank at most two inside \(U\). There are eleven such traces,
and their length-five chain bound permits at most one member
per trace. Every member of \(\mathcal P\) contains \(\ell\).
Its leaf-frequency score is therefore at least
\(|\mathcal P|-11\ge167>0\), violating the weak Frankl
inequality. This excludes the last row.

## Replay

From this directory, with Node.js 26.13.1 and CPython 3.13.17:

```sh
python3 replay-forty-one-shape.py
node enumerate-forty.cjs 41 > projected-forty-one.json
python3 refine-forty-one.py projected-forty-one.json refined-forty-one.json
python3 exclude-forty-one.py refined-forty-one.json
```

The last program independently verifies the six masks' capacities
and checks the core, edges and chain properties of the last row.
The same enumerator's default 40-budget mode and the previous
40-budget exclusion were replayed as a regression control. Replay
logs and hashes are in [the receipt](replay-forty-one-receipt.txt).
The next unexcluded eight-isolate count is 42.

## Lean check for the leaf-frequency step

[FranklColeafSlice.lean](../../../lean/FranklColeafSlice.lean) proves
`FranklForcingFiber.coleaf_slice_pair_omissions_unique` and
`FranklForcingFiber.coleaf_slice_one_leaf_missed_at_most_half`.
Assume a finite union-closed family of subsets of `D` with no strict
four-member chain that contains both `D` and each `D.erase x`
for `x ∈ D`. For any distinct `u,v ∈ D`, there is at most one
member omitting both, and at least one of `u,v` has twice its
omission count at most the family size. This is the leaf-slice
step after erasing the common isolate trace `U`. The full
41-omission proof uses the preceding written reductions and replays.

With the pinned Mathlib dependency objects on `LEAN_PATH`, replay
from the Frankl project directory:

```sh
SRC="$PWD/lean/FranklColeafSlice.lean"
OUT="$(mktemp -d)"
lean -j1 -M2450 -DwarningAsError=true --root="$PWD/lean" \
  -o "$OUT/FranklColeafSlice.olean" "$SRC"
```

Both audits list only `propext`, `Classical.choice`, and
`Quot.sound`. The [clean replay](coleaf-lean-replay.txt) records
the pinned revisions, source hash and checker output.
