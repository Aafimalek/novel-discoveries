# Four-extension cuts at the 45-omission budget

Assume weak ground minimality, height at most six, one forcing
source, exactly eight isolates and at most 45 omissions of
source-containing traces of rank at least three. Every pair has a
present four-extension and every present four has a present
five-extension. These are written reductions with exact counts.

## Pair stars

A full missing four-star over a pair (U) requires fifteen four
and at least 21 triple holes by the
[earlier incidence count](forty-one-structure.md#a-pair-with-the-full-four-star-missing).
The pair (U) is absent. If present, it forces all thirty
off-core triples in the star fours to be absent. At most one of
the six core triples over (U) can be present, since two would
unite to a missing four. The resulting (15+30+5) holes exceed
the budget.

Let (g) count outside-star four holes. The mandatory counts
give (g+b+cle9). With (bge4) there can be at most one
missing five outside the star, since two need at least seven
different outside four holes, while (gle5).
Each missing five containing (U) needs its own outside four.
If (bge5), then (gle4) and the only case is (b=5,g=4,c=0).
For (ble4) no six can be missing either.

In the case (b=5,g=4), the four outside four holes all lie in
the one outside five hole (F). They must each contain one
point of (U) to support the four five holes containing (U).
Thus (F={u}cup D) where (uin U) and (D) contains four
points outside (U). The four five holes through (U) have the
form (Ucup(D-{x})). Their intersection is (U), so they
cannot block the four five-extensions of any particular four.
Every present four is outside the star. It lies below at most
one missing five through (U) and at most one outside five
hole. It therefore has a present five-extension.

Among all fours, the only potential blocker for the core
join argument occurs when all four missing fives extend the
same four over (U). This needs (b=4) with all four fives
through (U), since the (b=5) case was just checked. As at
budget 44, the negative costs from repeated missing core slices
are at most (4L). Even with a blocked four, the pair cannot
repeat together with a core triple, and at most two core triples
can repeat together. The possible present core triple costs
at most two.

At most three off-core triples are exceptional. Four would
need at least (4cdot4-6=10) outside four holes, using the
one-four bound on each pair of shadows. Any small trace other
than (U) has at least five off-core triple-extensions and can
reach a nonexceptional one. With at most one exception, the
score is at least (2L-4>0) using (ble5). With two,
(gge7) forces (ble2) and the score is at least two.
With three, (g=9) and (b=c=0). Their three shadows each
need four outside fours, so every pair of shadows intersects
to fit in nine holes. Consequently the union of each pair of
exceptional triples is a four. Every five is present, so at
most one of these three slices can repeat. Their total cost is
at most (2L+4), making (Sge2L+2>0). This excludes the
missing star.

## Present fours

If a present four (A) has all five-extensions missing, its
16 replacement fours and four extending fives are missing.
The [budget-44 incidence argument](forty-four-present-four.md)
requires at least 20 triple holes. At most five further holes
remain. A missing six requires three extra fives, two extra
fours and itself, so every six is present. Any second present
four lacking a present five-extension would force at least
26 missing fours between the two replacement families. At
most 21 four holes are possible, so every other present four
has a present five-extension.

An exceptional triple outside (A) needs at least three
extra four holes. There can be at most two such triples,
since three would need at least (3cdot3-3=6) distinct extra
fours. A trace of rank at most two has at least four outside
triple-extensions and thus reaches a nonexceptional one.
The internal triples contribute at worst (-2L-8), as in
the budget-44 argument. With no outside exceptions, (ble9)
gives (Sge6L-18>0). With one, (ble6) gives a present
five above it and (Sge4L-12>0).

With two outside exceptions, exactly five extra fours are
needed and their extra shadows intersect. Their union is
therefore a four different from (A). All missing fives
contain (A). At most one can extend this union, so the
two outside exceptions cannot both repeat. Their total cost
is at most (2L+2). With (b=4), the score is therefore at
least (4L-10>0). This proves the present-four reduction.

Run `python3 -B check-budget45-four-extensions.py` for the
[finite shape and score checks](budget45-four-extensions.log).
The budget-45 missing-six and projection cases remain open.
