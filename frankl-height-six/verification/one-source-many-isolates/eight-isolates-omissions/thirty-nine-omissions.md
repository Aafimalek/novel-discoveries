# One source and eight isolates require at least 40 larger omissions

Under the [previous hypotheses](thirty-six-structure.md), a weak ground-minimal
height-six Frankl counterexample with one forcing source and exactly eight
isolates has at least 40 missing source-containing traces of rank at least
three. This is a written argument with exact replay, not a Lean theorem.
Other configurations are not covered.

Use the previous notation: P is the source-containing trace family, B the
source-avoiding family, b_T its exact trace-slice count, L≥4 the number of
leaves, and (d,a,b,c) the missing counts at ranks 3–6. Ranks 7 and 8 are
forced. Suppose the total budget is at most 39. The isolate frequency sum is
S=Σ_T (b_T−1_{T absent})(2|T|−8)≤0. Below a P chain of length 4, 5 or 6,
the respective slice caps are L+1, 1 and 0. The full trace gives at least
8(L+1) to S.

## Chains through budget 39

Two missing sixes with at most four common points force ten different
missing fives and at least nineteen missing fours, plus ten triples
from the first six, exceeding the budget. If they share five points,
they force nine missing fives and at least fifteen missing fours.
Each six has at least five required missing fours containing its
external point, because only five fours lie entirely in the intersection.
Each of those fours has at least two missing triples containing the
external point. Each such triple lies in at most three fours inside
its six, so at least four missing triples use that external point.
Ten triples inside the first six and four external to it from the
second are distinct. The budget would be at least 2+9+15+14=40.
Thus c≤1.

A present four with all four five-extensions absent forces sixteen
distinct single-replacement fours absent. As before, at most four
triples have degree four in these fours, and all others have degree
at most two. With at most nineteen missing triples, there are at most
46 incidences, short of 48. Every present four extends to a present
five, and thence to a present six. An exceptional triple has all
five four-extensions absent, but cannot have all ten five-extensions
absent: that forces twenty missing fours and twelve missing triples,
a total of at least 42 holes. So h(T), the maximum P chain length
including or above a triple T, is at least four if T is exceptional
and at least five otherwise, plus one if T is present. If a trace
of size at most two has no triple superset with h≥5, extend that
trace to a pair. All triples over the pair must be absent and
exceptional, forcing the full four-star of the pair to be absent.

## The pair-star case

Let U be a pair with all its fifteen four-extensions absent. At most
one of the six triples U+i can be present, since the union of two gives
an absent four. Each four U+i+j needs at least one of its two other
triples absent; these holes are distinct across fours. If U+i is
present, the five fours containing it need both other triples absent.
There would then be at least 5+15+5=25 triple holes, beyond the budget
with fifteen four holes. Thus all six U+i are absent and d≥21. At most
three holes remain outside these 36 mandatory holes. Hence b≤3 and
c=0. The pair U itself must be absent: if present, it would force all
thirty other triples of its four-extensions absent by union closure.

The only exceptional triples are U+i. Any other triple has at most
one four-extension in the star and cannot have its other four absent
with only three extra holes. Every trace of rank at most two other
than U has a triple superset not containing U, so the usual chain
argument makes its net score nonnegative.

An exact B slice containing two or more sets contains a strict
inclusion A⊂A' by union closure. If its trace is U and some U+i slice
is nonempty, joining A' with a member of that slice gives a strict
three-member B chain. Likewise if a U+i slice repeats and a distinct
U+j slice is nonempty. The join trace has rank three or four. Above
it a four-member P chain exists: choose a containing four, a present
five extension (at most three fives are absent), a present six, and
the forced ranks seven and eight, using the last four ranks.
The resulting seven-member chain violates height six. Thus at most
one of the seven absent core traces has negative net contribution,
with cost at most 4L since all have h≥4. Therefore
S≥8(L+1)−4L−6>0. This excludes the pair star even with three additional
holes, not just at the exact 36-omission budget.

## Other masks: limiting repeated slices

Without a full star, the net scores below rank three are nonnegative.
Put an edge on two exceptional triples whose union is a four with a
guaranteed present five extension. That guarantee holds if b<4 or if
fewer than four extensions are eligible to be missing; eligibility
requires at least four missing sub-fours. As in the pair-star case,
both slices cannot repeat, since the join would give a three-member
B chain below four P members. Repeated slices are absent triples
(present triples have h≥5), and so cost at most 2L each. Other
exceptional slices cost at most 2 each. Given any upper bound α on
the number of repeats, with α≤4, the score therefore is at least

    8+(8−2α)L−2(t−α)−2b−4c ≥ 40−6α−2t−2b−4c,

where t counts actual exceptional triples. The replay uses the
independence number, capped by e (the number of missing exceptions)
when available. For α>4 this bound at L=4 would not be justified,
so the code keeps those instances unresolved rather than using it.

The previous incidence search gives 36 projected groups and 28,744
normalized residual mask records (including possible duplicates across
groups). It dispatches pair stars using the proof above. For small t,
it checks the exact count of exceptional triples and all possible
d,b,c,e, subject to the old score, the budget and the missing-five
cap. For large t the incidence threshold supplies a minimum possible
d, which safely maximizes allowed b. The replay uses all possible
b,c in that relaxation, and the actual t in the new score.

There are 228 graph checks. Only six initially fail the strict-score
test. All six require (t,a,d,b,c,e)=(3,16,16,6,1,3). Each has a
unique eligible missing six, which contains exactly five eligible
missing fives; all five must therefore be absent. All three pairs
of exceptional triples unite to the same four. Only two of those
five forced omissions extend that four, and there can be at most
one further omission among its extensions. A present five extension
therefore exists, giving a clique and α=1. The resulting lower score
at L=4 is 12, a contradiction.

Run `node replay-thirty-nine.cjs` to verify the finite arithmetic.
The mathematical reductions, in particular the slice argument,
are not themselves checked by that script. Budget 40 remains open.
