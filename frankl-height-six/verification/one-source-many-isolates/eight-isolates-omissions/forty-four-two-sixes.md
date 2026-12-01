# At most one missing six at budget 44

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 44
missing source-containing isolate traces of rank at least three.
At most one rank-six trace is missing. This is a written reduction
with an exact finite capacity replay.

Use the [earlier budget-44 reductions](forty-four-structure.md) and
the [chain caps and isolate score](forty-two-structure.md).
There are $L\ge4$ leaves, all source traces of ranks seven and eight
are present, and $S\le0$. With at least $219-44=175$
source-containing members, there must also be at least 175
source-avoiding members.

## The internal holes

Suppose two sixes are missing. Their intersection is a five $U$.
Write the sixes as $U+x,U+y$, their union as $W$, and the outside
isolate as $z$. The earlier reductions require at least two missing
fours through $z$, so the omission budget inside $W$ is at most 42.
The two sixes need at least nine internal missing fives and
sixteen internal missing fours.

Each six has at least ten missing fours. If one had at least
eleven, there would be at least seventeen internal missing fours,
as in the [budget-43 argument](forty-three-two-sixes.md#two-missing-sixes-force-at-least-41-internal-omissions).
That six would contain at least eleven missing triples by incidence.
The other six has at least five missing fours containing its point
outside the first six. Each needs at least two missing triples
through that point, and each such triple is in at most three of
those fours, forcing another four internal missing triples. The
internal total would be at least $15+17+9+2=43$. Thus each
six contains exactly ten missing fours and exactly five missing
fives. The four holes are the pairwise intersections of the five
holes on that side, by the same saturated incidence argument.

In either six, its five missing fives and ten missing fours are
precisely those containing a point $w$ of the six. The common
five $U$ must be missing, since otherwise the two $w$'s would
be the two different outer points and the sets of missing fours
would be disjoint. If the $w$'s were distinct points of $U$,
there would be seventeen internal missing fours and hence at
most fourteen internal missing triples. Each six would have
exactly ten missing triples, since the opposite side requires
four other triples. Saturation within each six would force its
ten star triples, and the stars with distinct $w$'s meet in
only three triples. This would give seventeen missing triples.
The point $w$ is therefore the same on both sides.

Each six has at most eleven internal missing triples even with
the common $w$, because at most fifteen such holes are available
in $W$ and four are required outside that six. If $k$ of its
ten star triples were present, their three incident star fours
would each need the unique triple omitting $w$ to be missing.
Those $3k$ fours are distinct: a missing four cannot contain
two present triples. Their nonstar triple children are also
distinct. The six would then have at least $10+2k$ missing
triples, giving $k=0$.

Thus the missing triples, fours, and fives in the two matched
stars contribute fourteen, sixteen and nine compulsory holes,
in addition to the two missing sixes. There are at most three
outside four holes. If there are two, just one other hole of
rank three, four or five can be added to the compulsory
configuration. If there are three, no additional hole is possible.

## The repeat count and score bound

Let $E$ be the set of triples $T$ avoiding $z$ whose four
$T+z$ is missing. These are the only low-rank traces that
can have negative score, by the [outside-point argument](forty-four-structure.md#missing-sixes).
Each reaches a present five through $z$, so an absent trace
whose avoiding slice repeats costs at most $2L$. A present
exceptional triple costs at most two, and a missing nonrepeating
one has nonnegative score. A slice repeats when it has at least
two members. In that case it has a strict comparable pair, by
union closure if the original two members are incomparable.

There are at most ten missing fives when $|E|=2$, and exactly
nine when $|E|=3$. With at most one repeating slice, the lower
score bound is at least $6L-22>0$ in either case. Thus at least
two slices repeat and their triples are missing.

When $|E|=3$, all three cannot repeat. Their three traces would
be mandatory star triples, so they all contain $w$. If the
union of two of them had rank four, it would reach the present
five obtained by adding $z$. This contradicts the repeat
obstruction: joining a member of one slice to the upper member
of a comparable pair in the other gives a three-member avoiding
chain below a four-member source chain. The same obstruction
rules out a union five that is present. Therefore each pair
of traces would have to meet exactly in $w$ and have a missing
union five. Their pairs outside $w$ would partition the other
six elements of $W$. The two outer points $x,y$ cannot lie
in the same compulsory star triple. The union of their two
different triples would contain both $x$ and $y$, so
would be a five outside both mandatory stars and hence present.

There are consequently exactly two exceptional repeats. Write $b$ for the
number of missing fives. Counting their costs, the two missing
sixes, and the mandatory full slice gives

$$
S \ge 4L-2b-2(|E|-2).
$$

This forces $L=4$ or $L=5$. It also bounds the total score
of all avoiding members of ranks at least five beyond the
$L+1$ mandatory full-trace members by
$D=2b+2(|E|-2)-4L\le4$. Each such additional member costs at
least two, so there are at most $\lfloor D/2\rfloor$ of them.

## Exhaustive capacity count

For $|E|=2$ the two selected triples either both lie in the
fourteen mandatory triple holes, or one uses the single
remaining omission. In the first case the checker enumerates
every optional internal four hole and every optional five hole.
The no-extra-upper-hole case also covers an additional triple
hole, since the upper-chain calculation ignores all source
ranks below four. In the second case there is no additional
upper hole. For $|E|=3$ the two repeats are chosen from the
fourteen mandatory star triples and the third member of $E$
is any other triple of $W$.

Any avoiding member with trace $Q$ not contained in a repeating
triple $T$ requires another avoiding member with trace
$Q\cup T$, by union closure. The joined member tops a strict
three-member avoiding chain. A present four-member source chain
above that union rules it out. The union of the two repeat
traces is itself such a required join. A joined trace of rank
$j\ge5$ consumes $2j-8$ units of the budget $D$, and
distinct required traces need distinct avoiding members.

The checker computes chains using only the exact source traces
in ranks four through eight. Every present four or five
extends to at least one present six and then to a seven and
the eight. This gives a four-member chain at or above any
such four or five. A five-member source chain in these ranks
must start with a present four and a present five above it.
An independent descending strict-successor computation checks
both length thresholds for every profile passing the pair-join
test. Ignoring any further chain at lower rank can only increase
the resulting capacity.

For each possible $Q$ of rank at most four, the checker rejects
it if a necessary join is forbidden by a chain or if the total
positive charge of its distinct joins exceeds $D$. For each
remaining $Q$, the avoiding slice has capacity one if the source
chain has length at least five, $L+1$ if it has length four,
and at most $2^L$ otherwise. Summing these capacities and the
bound $L+1+\lfloor D/2\rfloor$ on the high ranks gives at most
92 avoiding members in every case. An independent looser bound, which
allows each individual join its own copy of the slack, gives at most
132. Both contradict the minimum
175.

Run `python3 -B check-budget44-two-sixes.py`. The
[receipt](budget44-two-sixes.log) pins the command, source hash,
profile counts and capacities. The rest of budget 44 remains open.
