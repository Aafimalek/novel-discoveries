# At most two missing sixes at budget 45

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates and at most 45 omitted
source-containing traces of rank at least three. At most two rank-six
traces are missing. This is a written argument with exact finite counts.

Any two missing sixes intersect in five points. The smaller-intersection
incidence bound in the [earlier proof](forty-two-structure.md#two-missing-sixes)
would require at least ten missing fives, nineteen missing fours,
sixteen missing triples and two missing sixes, a total of 47.
For intersection size five, the
[two-six incidence count](forty-three-two-sixes.md#two-missing-sixes-force-at-least-41-internal-omissions)
already forces at least sixteen missing fours and fourteen missing
triples inside the pair union.

Four distinct missing sixes would force at least
(4cdot5-inom42=14) different missing fives. Each of the sixes
needs five internal missing fives, and any two share at most one.
With the forced sixteen fours and fourteen triples, this gives at
least (14+16+14+4=48) omissions.
Three missing sixes similarly force at least twelve distinct
missing fives. Their total is already (12+16+14+3=45), so there
are exactly sixteen missing fours.

Write two of the sixes as `U ∪ {x}` and `U ∪ {y}`, with `|U| = 5`.
Both have exactly ten internal missing fours. If either had
eleven or more, the pair would force at least seventeen different
missing fours by the earlier overlap count. The five missing fives
need twenty hole-four incidences. The ten available missing fours
can each count at most twice, so they all lie in two missing fives.
They are precisely the ten pairwise intersections and all contain
the point common to the five missing fives. At most four fours are shared between the
sixes. Equality at sixteen total fours forces those shared four
holes, so the shared five (U) is missing and the distinguished
point (w) is the same point of (U) on both sides. Distinct
points in (U) would give just three shared fours. Consequently
the only missing fours are the fours containing (w) in
(U+x) or in (U+y).

If the third missing six uses the point outside (U+x+y), it
contains only five points of that union and hence at most five
of the missing fours. Otherwise it is a six-subset of (U+x+y)
different from the first two, and omits a point of (U). It
contains no missing fours if that point is (w). In the other
case it contains (w,x,y) and three other points. Three of
its ten fours through (w) use both (x) and (y), so at
most seven of its fours are missing. This contradicts the
ten missing fours necessary in every missing six.

Run `python3 -B check-budget45-three-sixes.py` for the small
independent enumeration of the matched-star saturation and
every candidate third six. The exactly-two case is separate.
