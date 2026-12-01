# Exactly two missing sixes are impossible at budget 45

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 45
missing source-containing traces of rank at least three. There cannot
be exactly two missing rank-six traces. This is a written reduction
with two independent exact finite capacity checks.

Use the [chain caps and isolate score](forty-two-structure.md) and the
[budget-45 four-extension reduction](forty-five-four-extensions.md).
There are $L\ge4$ leaves, all source traces of ranks seven and eight
are present, and $S\le0$. The source side has at least $219-45=174$
members, so the avoiding side has at least 174.

## Isolating the exterior holes

Two missing sixes have intersection of size five. The incidence bound
for intersection of size at most four requires at least 47 omissions
by the [earlier argument](forty-three-two-sixes.md#two-missing-sixes-force-at-least-41-internal-omissions).
Write them as $U+x,U+y$, where $|U|=5$, and let $W=U+x+y$.
Write $z$ for the remaining isolate. As at
[budget 44](forty-four-two-sixes.md#the-internal-holes), there are
at least 41 internal holes, including at least fourteen triples,
sixteen fours, and nine fives. At most four holes contain $z$.

Let $k$ count missing exterior fours, meaning those that contain $z$.
Each triple containing $z$ extends to at least five exterior fours,
and so does each trace of rank at most two after adjoining $z$ if
necessary. Some such four is present. A triple $T$ inside $W$ can
use the particular four $T+z$ whenever it is present. By the
four-extension reduction these present fours extend to a present five
and then to a six, seven and eight. Thus the only low-rank scores
that may be negative are those of the $k$ triples in
$E=\{T\subset W: |T|=3,\ T+z\text{ is missing}\}$.
Each of these triples still reaches a present five through $z$:
otherwise its exterior four and all four exterior five extensions
would be missing, exceeding the exterior budget.

When $k=0$, with at most thirteen missing fives the score is at
least $8L-26>0$. When $k=1$, with at most twelve missing fives the
score is at least $6L-24$. Its only nonpositive possibility has
$L=4$ and twelve missing fives. This uses the full budget, since
the two sixes, fourteen internal triples, sixteen internal fours,
twelve fives and one exterior four already account for 45 holes.
With exactly sixteen internal fours, the two sides have exactly
ten-omission stars with the same point, as in the budget-44 argument.
Their nine mandatory five holes are the only possible five holes.
Indeed an internal five outside those stars has at most two
mandatory four holes below it, and an exterior five needs three
exterior four holes below it. This contradicts twelve missing fives.
Thus $2\le k\le4$.

## The internal stars and the remaining fives

The internal omission budget is now at most 43. If either missing
six contains at least eleven missing fours, the
[budget-44 incidence bounds](forty-four-two-sixes.md#the-internal-holes)
give at least seventeen internal missing fours and fifteen
internal missing triples in $W$. Equality is necessary, and there
must be exactly nine internal missing fives. Each six then has
exactly five missing fives, including the common five $U$,
forcing its ten star fours.

A six with twelve or more missing fours together with one with
eleven would give at least eighteen distinct four holes in $W$.
If the other six has exactly ten, its star has at most four four
holes within $U$, again giving at least eighteen. Thus the side
with more than ten has exactly eleven fours. It has exactly
eleven missing triples, since the other outer point requires four
further triples. All eleven missing triples must have degree three
into the eleven missing fours, to supply their thirty-three
incidences. A triple omitting the star point has degree at most
two, because it has at most one parent among the ten star fours
and at most one additional parent. There are only ten triples
containing the star point, a contradiction.

Thus there are exactly ten missing fours on each side, all star
fours. The common five $U$ must be missing, since otherwise the
two four stars would be disjoint. If their star points were
different, the two stars would give seventeen missing fours
in $W$ and allow at most fifteen missing triples. Each six has
at most eleven missing triples because the opposite outer point
forces four others. As at budget 44, making any star triple
present would require at least twelve triples within the same
six. Thus all ten star triples are missing in each six. The
two triple stars with different points would give seventeen
missing triples in $W$, a contradiction.

Write $w$ for the common star point. The fixed internal fours and
fives have counts sixteen and nine. The union of the two triple
stars has fourteen members. If $\delta$ of these star triples
are present, including $\delta_U$ inside $U$, they lie in
$3\delta+\delta_U$ distinct missing star fours. In fact, a star
triple outside $U$ has three such parents, a star triple inside $U$
has four, and a missing four cannot contain two present triples.
Each parent needs its single nonstar triple child to be missing,
and these children are distinct because adjoining $w$ recovers
the parent. This forces at least $14+2\delta+\delta_U$ internal
triple holes. With $k\ge2$, at most sixteen internal triple holes
are affordable. Therefore the only departure from an entirely
missing triple star is one present outer star triple accompanied
by its three missing nonstar children. That uses both extra holes
when $k=2$. Otherwise all fourteen star triples are missing.

An additional internal five would have at most two mandatory
four holes below it. Indeed it either omits $w$ or contains both
outer points $x,y$. It would need at least two additional internal
four holes, beyond the omission of the five itself. At most two
optional holes are available, so no additional internal five is
possible.

An exterior five needs at least three exterior four holes below
it. It can occur only when $k=3$, and then it uses the final
available omission. Its three missing exterior four children
are the entire set of exterior four holes, and its inner four
must be one of the sixteen mandatory missing fours. The fourth
exterior four child is present. Thus the replay
either uses just the nine mandatory five holes, or fixes the
whole rank-four mask from a mandatory inner four $Q$ and a
choice of three out of its four triples.

## Score and capacity

Let $R\subseteq E$ be the set of repeated exceptional slices and
put $r=|R|$. A present exceptional triple reaches a length-five
source chain by adding itself to the chain above it, so its
avoiding slice has at most one member. Thus every repeated
exceptional trace is missing, and its score costs at most $2L$.
Every other exceptional trace costs at most two. Counting the
full avoiding slice and the omitted fives and sixes gives
\[
  S\ge (8-2r)L-2(k-r)-2b ,
\]
where $b$ is the number of missing fives. With $r=0$ this is
positive. The residual budget for avoiding sets of rank at least
five beyond the $L+1$ mandatory full-trace members is therefore
$D=2b+2(k-r)-(8-2r)L$.

Each pair of repeated triples forces its union trace by union
closure. Its slice has a strict comparable pair, which creates
a three-member avoiding chain upon joining a member of the
other slice. A present five extending the union therefore
forbids it. Each distinct required union of rank $j\ge5$
also charges $2j-8$ to $D$. Among the only possible four-repeat
profiles, all four triples are mandatory star triples and no
exterior five is missing. The pair test rejects all of them.
Hence the coefficient $8-2r$ is positive. The finite replay
checks all $L\ge4$ with enough slack for the mandatory joins
and verifies that none exceeds ten.

A candidate avoiding trace $X$ of rank at most four must
also realize $X\cup T$ for every $T\in R$ with $X\not\subseteq T$.
The same three-member chain obstruction applies, and all distinct
positive-rank joins, including the pair unions, must fit in $D$.
If there is no exterior five hole, each low trace extends to
a present five through $z$, so the capacity $L+1$ is valid.
When there is an exterior five hole, the exact four mask gives
capacity one if some present four and five extend $X$ in a
chain. If just a present five is known above $X$, use $L+1$.

Every other low trace still extends to some present six and
then a seven and eight. Its avoiding slice is union closed
with height at most three. It cannot shatter three leaves:
representatives for a chain of four traces on those leaves
would give a strict chain in the slice by taking cumulative
unions. A family of subsets of $L$ leaves shattering no triple
has at most $1+L+\binom L2$ members. For completeness, delete
one leaf and split the family into the projections of the
sets containing or omitting it. Their union still shatters no
triple and their intersection shatters no pair, since otherwise
adjoining the deleted leaf would shatter a triple. Induction
using the two bounds and Pascal's identity gives the displayed
sum, with the same argument for forbidden sizes two and one.

When $b=9$, the check does not need to specify the exact four
mask. For $k=2$ it accepts any repeated triples in $W$. For
$k=3,4$ it allows at most $4-k$ nonmandatory repeats, covering
the remaining rank-three omissions. When $b=10$, it enumerates
the mandatory inner four $Q$, its three exterior four holes,
and all nonempty subsets of their mandatory triple children
as repeats.

The two programs use integer masks and literal subsets,
respectively, and independently obtain the same 5,051 profiles,
1,070 capacity checks, and maximum avoiding bound 128. This
is below 174, so exactly two missing sixes is impossible.

## Replay

Run from this directory:

    timeout 25 nice -n 10 python3 -B check-budget45-two-sixes.py
    timeout 25 nice -n 10 python3 -B verify-budget45-two-sixes.py

The [receipt](budget45-two-sixes.log) pins the commands, source hashes,
inputs and matching output tables.
