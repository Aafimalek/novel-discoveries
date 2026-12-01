# Initial structural reductions at the 44-omission budget

In a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 44
source-containing omissions of rank at least three:

- Every pair has a present four-extension.
- There are at most two missing sixes.
- If two sixes are missing, at least two missing fours contain
  the isolate outside their union.

These are written reductions with exact finite arithmetic checks.
Use the height caps and isolate score (Sle0) from the
[budget-42 argument](forty-two-structure.md).

## Pair stars

If every four over a pair (U) is missing, the same incidence
argument gives 15 four holes and at least 21 triple holes. The
pair (U) is absent, because its presence forces the thirty
off-core triple holes from the star fours, exceeding 44 holes.
Let (g) be the number of four holes outside the star, so
(g+b+cle8), where (b,c) count missing fives and sixes.

If (bge4) and (gle3), then each missing five contains (U).
It requires an outside-star four, and each such four extends
to at most one five containing (U). This would give
(ble gle3). The only remaining possibility with (bge4) is
(b=g=4,c=0), and there is no missing six when (ble3).
An outside-star five hole in the (b=g=4) case must contain all
four outside-star four holes. Two different fives cannot both
contain four different fours, so there is at most one such
five. A present four is outside the star and has at most
one possible five-extension containing (U) and at most one
further missing five-extension. It always extends to a
present five.

For (ble3) every four has a present five-extension. For (b=4),
a four over (U) can fail to have one only if all four missing
fives extend that same four. There is at most one such blocked
four, since the four extensions of different fours differ.
If the pair slice repeats, it cannot coexist with a repeating
core triple: the triple union has a four-extension different from
the blocked four and therefore a present five above it.
Two repeating core triples require their union to be the
blocked four. There can be at most two such triples, since
three different core triples have distinct pairwise unions.
Thus the total cost of negative scores at the pair and missing
core triples is at most (4L). The possible present core
triple costs at most two, as in the earlier argument.

Each off-core exceptional triple needs at least four outside
star fours. Two need at least seven and three at least nine.
A small trace other than (U) can extend to a nonexceptional
off-core triple by choosing a pair other than (U), which has
at least five off-core triple-extensions. Every off-core
exceptional triple has a present five-extension since (ble4).
The other chain bounds therefore hold as before. With at most
one off-core exceptional triple,
(Sge8(L+1)-4L-2-2L-8=2L-2>0).
With two, (gge7), so (ble1) and
(Sge8(L+1)-4L-2-4L-2=4>0).

## Missing sixes

Two six holes must meet in five points because the disjoint
incidence bound for smaller intersection requires at least
47 omissions. The earlier [two-six argument](forty-three-two-sixes.md)
forces at least sixteen four and fourteen triple holes inside
the union of any such pair. Three six holes have at least
(3cdot5-3=12) different missing internal fives, as two
different sixes share at most one five. The total would be at
least (16+14+12+3=45).

For exactly two missing sixes, their union already accounts
for at least 41 holes including at least nine missing fives.
Write (z) for the remaining isolate. At most three holes
contain (z), and every six containing (z) is present.
Every present four through (z) has four five-extensions, so
one is present and leads to a five-member chain. As in the
budget-43 proof, all low-rank score terms are nonnegative except
possibly the triples (T) whose four-extension (T+z) is missing.
Such a triple has a present five through (z) above it and costs
at most (2L). With zero outside four holes, (ble12) gives
(Sge8(L+1)-24-8>0). With one, (ble11) gives
(Sge8(L+1)-2L-22-8>0). The first unresolved shape here
has two or three outside four holes.

Run `python3 -B check-budget44-initial.py` for the exact
[incidence and repeat count replay](budget44-initial.log).

## One-six projection at budget 44

The [two-six exclusion](forty-four-two-sixes.md) leaves at most one
missing six. The [present-four reduction](forty-four-present-four.md)
restores the chains needed by the budget-43 score and projection.
The pinned Node stage and an independent group-list calculation
agree on 53 coarse groups, and the shadow, triple-degree and
single missing-six incidence cuts leave 39. There are no
one-exceptional-triple groups after those cuts.

The written ((2,14)) and ((2,15)) exclusions at
[budget 43](forty-three-projection-reductions.md) use only the
chain caps, (t,a), the score condition, and at most one missing
six. They therefore still apply. The first streaming batch
gave 11 empty refined lists and 30 rows in ((3,16)).
These 30 rows have the exact six upper-rank patterns already
excluded at budget 43, adding only (d=20). The score still
forces three repeating missing triples with (b=7,c=1).
The previous capacity bound of at most 68 avoiding members
is below the new requirement (219-44=175).
Thus the first 12 replay groups are all excluded, and
25 projection groups remain.

From this directory:

```sh
python3 -B stage-budget43-projection.py "$WORK" --node "$NODE" --budget 44
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$WORK/project-five-exceptional-44.cpp" -o "$WORK/project"
(ulimit -v 2500000; timeout 26 nice -n 10 "$WORK/project" 44 16 3 21) > "$WORK/projected-3-16.json"
python3 -B "$WORK/refine-budget44.py" "$WORK/projected-3-16.json" "$WORK/refined-3-16.json" --budget 44
python3 -B check-budget44-first.py
```

The [stage](budget44-stage.log), [stream](budget44-first.log),
and [transfer check](budget44-first-check.log) pin the exact inputs.

The next twelve small-exception projections and exact refinements
all finished. Six refined lists were empty, so 19 groups remain
at this checkpoint. The six nonempty groups ((3,17),(3,18),(3,19),
(4,17),(4,18),(4,19)) have 702, 3,258, 255, 4, 199 and 954
rows, respectively. Their pinned refined inputs are archived.

The independent refiner now represents each finite incidence by a
precomputed integer mask. The exceptional-shadow, eligible-five,
eligible-six, and repeat checks still use the same exact edges
between layers. It reproduced all twelve second-batch outputs
and both older budget-42 controls byte for byte. Its largest
control handled 45,354 projected rows in 2.32 seconds.

[Original bounded projection and refinement](budget44-second.log).
[Independent integer-mask refinement control](budget44-indexed-control.log).

All thirteen projections with at least five exceptional triples
completed. Eleven exact refinements had empty residual lists.
The two nonempty groups are ((5,19)) with 14 rows and ((5,20))
with 120 rows. Together with the six small-exception residual
groups, these are the only unresolved groups at this checkpoint.

```sh
(ulimit -v 2500000; timeout 26 nice -n 10 "$WORK/project" 44 20) > "$WORK/projected-5-20.json"
python3 -B "$WORK/refine-budget44.py" "$WORK/projected-5-20.json" "$WORK/refined-5-20.json" --budget 44
```

[All high-exception projections and refinements](budget44-high.log).
