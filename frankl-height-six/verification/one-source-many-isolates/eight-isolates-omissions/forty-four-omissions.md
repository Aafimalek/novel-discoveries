# One source and eight isolates require at least 45 larger omissions

In a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source and exactly eight isolates, at least **45**
source-containing isolate traces of rank at least three are absent.
This is a written proof supported by exact finite replays.

Suppose at most 44 such traces are absent. The source has at least
(219-44=175) members. The weak frequency condition at the source
therefore requires at least 175 avoiding members. The
[pair-star](forty-four-structure.md),
[present-four](forty-four-present-four.md), and
[two-six](forty-four-two-sixes.md) reductions give the same chain
caps and at most one missing six as at
[budget 43](forty-three-omissions.md). Every exceptional triple
has a present five-extension. Here exceptional means that all
its four-extensions are missing.

The pinned projection and the independent arithmetic enumeration
agree on 53 necessary coarse groups. Fourteen incidence cuts
leave 39. The two written profiles ((2,14),(2,15)) use inequalities
independent of the omission budget once the chain assumptions hold.
They transfer from budget 43. The rest were projected and refined
exactly, yielding 28 empty lists and nine nonempty lists. The
[projection record](forty-four-structure.md) pins the commands and
inputs. The integer-mask refiner matched the earlier exact refiner
byte for byte on all twelve second-batch controls.

## Score, joins, and capacities

Let (Lge4) be the leaf count. Write (t) for the exceptional
triple count, (e) for its missing part, (r) for the number of
repeating missing slices, and (b,c) for missing fives and sixes.
A nonrepeating missing slice has nonnegative frequency score.
A present exceptional slice costs at most two. A repeating missing
slice costs at most (2L). Accounting for the mandatory full
avoiding slice gives the lower bound
[
  Sge (8-2r)L+C,qquad C=8-2(t-e)-2b-4c .
]
For the bucket that designates any five exceptional triples,
the projection can omit (e). Using (e=r) gives a valid
weaker lower bound. The checker independently computes the
repeat bound from the known present fives.

For a proposed repeat set, each distinct pair union of its
triple traces must occur as an avoiding trace by union closure.
Each such trace of rank (kge5) contributes at least (2k-8)
above the baseline. Their total charge cannot exceed the slack
(-C-(8-2r)L). Also a present chain of length four over a join
forbids that pair of repeats by the three-member avoiding-chain
obstruction. All residual repeat bounds are at most four.

When (rle3), the positive coefficient of (L) gives a finite
range of leaf counts. For each such count and repeat set, consider
a low avoiding trace (Q) of rank at most four. Whenever
(Q
otsubseteq T) for a repeated triple (T), the join of a
member at (Q) with the upper member of a comparable pair at (T)
requires trace (Qcup T). This trace cannot lie below a
present chain of length four. When its rank is at least five,
its score charge adds to that of the distinct required pair
unions. Count only the low slices passing both necessary
conditions. The usual chain-height caps give capacities
(0,1,L+1) when the known upper height is at least six, exactly
five, or exactly four. In all other cases (2^L) is a safe
capacity. There are at most (L+1+lfloor	ext{slack}/2floor)
members of rank at least five, because every extra such member
costs at least two. The resulting maximum avoiding capacity is
104, below 175. Independent descending-rank and subset-propagation
calculations agree on every upper height used.

If (r=4), the slack is (-C). The checker excludes any
such repeat set with excessive mandatory positive charge.
In particular, three ((4,18)) rows with six missing fives
force two distinct rank-five joins and one rank-six join.
They cost eight units against slack four. All other surviving
four-repeat profiles have four missing fives and the common
four-core from the [co-leaf argument](forty-one-omissions.md#the-remaining-four-triple-core).
Equality forces all four exceptional slices to be full and
leaves no positive-rank avoiding members beyond the required
full slice. Only non-full traces inside the core are possible,
and at most eleven members at small traces can hurt the
co-leaf frequency score. The resulting score is at least
(175-11=164>0).

The first retained group, ((3,16)), has 30 rows and the same
six upper-rank patterns already checked at budget 43. The final
checker handles the other 5,506 rows, including all 776 co-leaf
profiles. Thus all 5,536 retained rows are excluded.

## Replay

From this directory:

```sh
python3 -B check-budget44-closure.py
```

This regenerates the necessary group lists, checks coverage
against the pinned receipts, and replays the structural and
residual calculations. See the [closure receipt](budget44-closure.log).

The independent four-repeat calculation is directly runnable as
`python3 -B check-budget44-four-repeat-charge.py refined-44-4-18.json`.
Its [receipt](budget44-four-repeat-charge.log) lists the three
distinct pairs of rank-five joins and the rank-six join in each case.
