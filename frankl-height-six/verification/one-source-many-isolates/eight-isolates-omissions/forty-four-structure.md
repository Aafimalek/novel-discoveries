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
