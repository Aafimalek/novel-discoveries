# Eight isolates require at least 27 larger source-trace omissions

In a weak ground-minimal Frankl counterexample of height at most six with
exactly one forcing source and eight isolates, at least **27** of the
source-containing isolate traces of size at least three are absent.
This is a necessary condition, proved by written reductions and a finite
integer replay, not a Lean theorem or an exclusion of the entire case.

Use the [one-source setup and score identity](../README.md).
Let `P` be the source-containing trace family, `b_T` the number of
source-avoiding members with isolate trace `T`, and `L >= 4` the number of
leaves. Every trace of size seven or eight belongs to `P`. Suppose that
the numbers `d, a, b, c` of holes (absent traces) at ranks three, four,
five and six sum to at most 26.

## Closure and chains

A hole at rank r has at most one present immediate subtrace: any two
different immediate subtraces have that hole as their union. Counting
incidences between missing fours and missing triples gives `3a <= 5d`;
between missing fives and missing fours it gives `4b <= 4a`. A missing six
forces at least five missing fives in it, which force at least ten
missing fours in it (four per five, at most two fives per four). These
fours force at least ten missing triples in it (three per four, at most
three fours per triple). Thus if `c >= 1` then `a,d >= 10`, `b >= 5` and the
budget forces `(a,d,b,c) = (10,10,5,1)`.

Every present four has a present five extension. Otherwise its four
five extensions are missing, each forcing all four other four-subtraces
to be missing. The resulting sixteen fours are distinct because the
five extensions intersect pairwise only in the original four. Then
`a >= 16, b >= 4, d >= 10`, spending at least 30. Every five has three
six extensions, so a present five has a present six extension.
Complete the chain with the forced ranks seven and eight.

Call a triple exceptional if all five of its four extensions are absent.
A nonexceptional triple has a five-member chain of present traces
strictly above it. For an exceptional triple `T`, at least one of its
ten five extensions is present: if all were absent, each would force
at least four missing fours, at least two of which do not contain
`T`. Any such four is unique to that five extension, since its union
with `T) is the extension. Thus those ten missing fives would force at
least twenty missing fours, exceeding the budget. An exceptional triple
therefore has a four-member present chain strictly above it.

Every trace of rank zero through two has a triple superset with a chain
of at least five present traces above or including the triple. Otherwise
each triple superset would be both exceptional and missing, and every
four superset would be missing. In particular, fix a pair extending the
original trace. All six triples and fifteen fours that extend this pair
would be absent. Each such four needs at least three missing triples,
and just two of its triples contain the pair. The additional missing
triple belongs to only one four extending the pair, since its union with
the pair is that four. This gives at least 21 missing triples and
15 missing fours, exceeding the budget.

## Fewer than five exceptional triples

The full upper shadow of the exceptional triples is in the missing
fours. Complementation converts this to a lower shadow of five-sets.
By [Kruskal–Katona](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/KruskalKatona.html#Finset.kruskal_katona),
the first five terms of the colex order have minimum shadow size 15.
In particular, five exceptions would require `a >= 15`, so `c=0`; and
`3a <= 5d` and the budget give `a <= 16`.

Choose five exceptional triples and relabel so one is {0,1,2}.
The replay exhausts all selections of four more triples with total
shadow at most 16, using monotonicity to prune. There are 15 selections
with three distinct shadows, all of size 15. If `a=15`, the missing fours
are exactly one of those three shadows, and `d <= 11`. If `a=16`, add
one arbitrary four not already in the shadow; now `d <= 10`. In either
case each of the `a` fours requires three missing triple incidences.
For each possible set of fours, the replay counts how many of those
fours contain each of the 56 triples. The sum of the `d` largest counts
upper-bounds the incidences of any `d` missing triples. Even at the
respective maximum `d`, this sum is always strictly less than `3a`, a
contradiction.

## The frequency score

Write `e,s` for the missing and present exceptional triple counts and
`t=e+s <= 4`. Let `h(T)` be the longest chain of traces in `P` containing
`T`. The prior height argument gives `b_T=0` if `h(T)>=6`, `b_T<=1` if
`h(T)>=5`, and `b_T<=L+1` if `h(T)>=4`.

The summed isolate frequencies give
`S = Σ_T (b_T - 1_{T not in P})(2|T|-8) <= 0`.
The chain bounds above give a nonnegative net term for every trace below
rank three and for each nonexceptional triple: a present trace has
`h>=6`, and a missing one has `h>=5`. A present exceptional triple
has `h>=5` and costs at most 2; a missing exceptional triple has
`h>=4` and costs at most `2L` after accounting for its omission.
Rank four is weight zero, and omissions in ranks five and six cost at
most `2b+4c`. The source-avoiding top and at least `L` co-leaf maxima
have full trace and contribute at least `8(L+1)`. Thus

    S >= 8 + (8-2e)L - 2b - 4c - 2s.

The coefficient of `L` is nonnegative, so take `L=4) for a lower bound.
The colex shadow minima for t=0 through 4 are 0, 5, 9, 12, 14.
The replay enumerates the over-approximation obtained by imposing these
minima, the budget and the elementary closure incidence inequalities.
For `c=0`, the minimum scores across t=0 through 4 are 20, 12, 4, 4, 2.
For `c=1`, only t=0,1,2 are possible and the minima are 26, 18, 10.
Every allowed score is positive, contradicting `S<=0`.

Run `python3 replay.py` to check the finite shadow and score claims. This
does not check the written reductions or Kruskal–Katona in Lean. The
next eight-isolate stratum starts at 27; the seven-isolate bound is
unchanged.

## Current lower bound

The [44-omission exclusion](forty-four-omissions.md) raises the
lower bound to 45 omitted source-containing traces of rank at
least three under the one-source, eight-isolate assumptions.
It is a written proof supported by exact finite computations.
Run `python3 -B check-budget44-closure.py` for the closure ledger.
The earlier 42-budget ledger remains available through
`python3 -B check-budget42-coverage.py`.

For the next budget, the [two-six reduction](forty-three-two-sixes.md)
shows that at most one six can be missing at 43 omissions. Its
remaining rank-capacity check is `python3 -B check-budget43-two-sixes.py`.

At budget 45, the [two-six](forty-five-two-sixes.md) and
[three-or-more-six](forty-five-three-sixes.md) reductions show that
at most one six can be missing. The [one-six exterior incidence
bound](forty-five-projection.md) eliminates the last group with just
one exceptional triple. Exact independent replays then excluded
[all six two-exception groups](forty-five-two-exception.md) and
[four small three-exception groups](forty-five-three-small.md).
Thirty-two groups remain at budget 45. The next group has three
exceptional triples and sixteen missing fours.
