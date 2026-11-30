# At most one missing six at budget 43

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 43
missing source-containing isolate traces of rank at least three.
At most one rank-six trace is missing. This is a written reduction
with exact finite computations for its last case.

Use the notation and the [chain and score bounds](forty-two-structure.md)
at budget 42. In particular, (Lge4), ranks seven and eight are
present, (Sle0), and the full avoiding trace has at least (L+1)
members. The avoiding total is at least the source-containing total.

## Two missing sixes force at least 41 internal omissions

Each missing six forces at least five internal missing fives, ten
internal missing fours and ten internal missing triples. Two such
sixes intersect in at least five points. If their intersection had size
at most four, the [earlier incidence argument](forty-two-structure.md#two-missing-sixes)
gives at least ten missing fives, nineteen missing fours, and sixteen
missing triples, already exceeding the budget. If there were three
missing sixes, their three collections of at least five missing fives
would overlap pairwise in at most one. Hence (bge12). Any two of
the sixes already supply at least fifteen fours and fourteen triples,
giving (d+a+b+cge14+15+12+3=44). Thus there are exactly two when
(cge2).

Write the two sixes as (U+x,U+y) with (U) a five, and call the
remaining isolate (z). Inside their union there are at least nine
missing fives and fourteen missing triples. If either six has at least
eleven internal four holes, then together they have at least seventeen.
For two sixes with at least eleven each, they can share at most five.
If the other six has exactly ten, its missing fours are exactly
the pairwise intersections of its five missing fives, so at most four
of them lie in (U). If both have exactly ten, and (U) is missing,
at most four are shared. If (U) is present, none are shared. In all
cases (age16) inside the union, giving at least
(14+16+9+2=41) internal holes. Thus at most two holes of ranks
three through six contain (z), and (ble11).

## Score reduction using the outside point

Any present four containing (z) starts a present five-member chain
through rank eight. At ranks five and six there are respectively four
and three extensions before accounting for at most two holes through
(z). Every trace of rank at most two and every triple containing
(z) can reach such a four. A triple (T) avoiding (z) can reach one
unless (T+z) is a missing four. Such an exceptional triple has a
present five-to-eight chain using some present five above (T+z).

All score terms below rank four other than these exceptional triples
are therefore nonnegative. The exceptional terms cost at most (2L)
each. With at most one outside four hole,
(Sge8(L+1)-2L-2cdot11-4cdot2=6L-22>0).
With two outside four holes, there are exactly 41 internal holes,
including nine fives, sixteen fours and fourteen triples. Now
(Sge8(L+1)-4L-2cdot9-4cdot2=4L-18>0) for (Lge5).

It remains to take (L=4) and two outside four holes.
The full trace contributes at least 40 and the rank-five and
rank-six omissions together cost 26. Each present exceptional
triple costs at most 2, and each missing one at most 8. Therefore
both exceptional triples must be missing. If their slice sizes
are (m_1,m_2), then (Sge18-2(m_1+m_2)). Nonpositivity forces
(m_1+m_2ge9), and each slice has at most five members. In
particular both repeat. The remaining positive score is at most
two, so the full slice has exactly five members, ranks six and seven
are empty, and rank five has at most one member.

## Exact finite capacity bound

Equality in the internal counts forces the two sixes to have exactly
ten missing fours each, sharing four of them in (U). Their five
missing fives are the fives containing one point (w) of (U).
The shared four holes imply that (w) is the same on each side,
since distinct points in (U) give only three shared fours.
The corresponding fourteen missing triples are precisely the triples
through (w) in either six. To see this, each six must have exactly
ten internal triple holes because the opposite outer point needs
at least four other triple holes. Its ten triple holes must all
have maximal degree three into the ten internal four holes.

The replay examines every choice of two of these fourteen triples
as the two exceptional repeats. Their four-extensions using (z)
are the two outside holes. For a possible avoiding trace (Q) of
rank at most four, and each repeat (T), consider (R=Qcup T)
if (Q) is not contained in (T). Joining a member of (Q) to
the larger member in the repeated slice yields a three-member
avoiding chain with last trace (R). If there is a present
source chain of length at least four over (R), this is impossible.
If (R) has rank above five, it is also impossible, because
(R) has rank at most seven and those ranks have no avoiding members.
A rank-five join requires that trace to be the sole rank-five
avoiding member. If (Q) requires two distinct rank-five joins,
its slice is empty.

Each surviving (Q) is bounded by its source chain length. The
replay computes that length from ranks four through eight using two
independent algorithms. Ignoring any additional chain members at
ranks at most three can only increase the avoiding capacity. It
sums the surviving bounds for every possible common rank-five
join, and adds six for the full slice and one possible rank-five
member. All 91 cases have at most **21** avoiding members. The
source has at least (219-43=176) members, a contradiction.

Run `python3 -B check-budget43-two-sixes.py`. The
[receipt](budget43-two-sixes.log) records the source hash, replay
command and exact distribution of bounds. The budget-43 exclusion
still requires the remaining structural and projection cases.
