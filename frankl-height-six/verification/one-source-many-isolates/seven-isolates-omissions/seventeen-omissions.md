# Seven isolates require at least eighteen larger omissions

In a weak ground-minimal height-at-most-six Frankl counterexample
with exactly one forcing source and seven isolates, the union-closed
source-containing trace family \(P\) omits at least 18 traces of
rank at least three. This extends the [sixteen-budget result](sixteen-omissions.md).
It is a written proof with exact finite replays. The full inequality
has no Lean verification. The prior Lean checks cover some of the
chain and antichain bookkeeping used below.

Assume at most 17 omissions, and retain the notation, the slice bounds,
and \(L\ge5\) from [the one-source setup](../README.md) and
[the leaf-weighted argument](twelve-omissions.md). Let \(d,a,f\)
count missing triples, fours and fives. All sixes and the full isolate
set \(I\) are present. A triple is **deep** if all four of its
four-extensions are missing. A **star** at \(x\) means all fifteen
triples through \(x\) are missing.

## Chain and counting facts through seventeen

A missing five forces at least four missing fours and six missing
triples within it, by the incidence argument in the twelve-budget
proof. For two missing fives their four-holes overlap in at most one
four and their triple holes in at most four triples. Thus \(a+d\ge15\)
if there are at least two missing fives, so \(f\le2\). A present
four always has a present five-extension, since there are three
extensions. A star and missing five would require at least
\(15+11-6=20\) distinct omissions, since a five with the centre in
it contains six centre triples, and one without it contains none.

There is at most one deep triple. A deep triple forces at least nine
triple holes in the region consisting of itself and its twelve side
triples. Indeed if the triple itself is missing, there must also be
at least two missing sides for each of the four outside points.
If it is present, all twelve side triples are missing. Two distinct
deep triples sharing two points have seven four-holes in their combined
shadows. Their triple regions share at most seven triples, five through
the common pair and two formed from the two noncommon points and one
common point. This forces at least \(7+18-7=18\) omissions. For
intersection size one or zero the four-holes are disjoint and the
triple regions share at most four triples, so the budget is exceeded
there as well. A deep triple and a star would already force
four fours and fifteen triples to be missing.

Every nondeep triple lies in a present four-to-seven chain, so its
\(h\) is at least four, or at least five when it is present. A pair
is exceptional when all five triples containing it are missing.
It still lies in a nondeep triple and thus under a present four.
Every lower trace that lies in a present triple with \(h\ge5\)
has the usual \(h\ge5\) cap, improved to \(h\ge6\) if the lower
trace is present. There are at most \(E\le3d/5\le10\) exceptional
pairs by triple-pair incidence. Repeated pairs of the exceptional
type forbid any avoiding triple slice strictly over them whose
\(h\) is at least four. The proof is the three-member avoiding join
obstruction used in [the earlier antichain bound](sixteen-omissions.md#the-antichain-bound).

Write that bound as
\[
 \Psi\ge 32-a-2f-\tfrac35d-E+(4-t/4-r)L, \tag{A}
\]
where \(r\) counts repeated exceptional pairs and \(t\) repeated
missing triples. Its hypotheses are the usual short-slice bounds
at ranks at most three. In particular the low avoiding traces
with \(h\ge5\) form an antichain. For the ordinary values of the
parameters the constant in (A) is at least \(3\), since
\(a+2f+3d/5\le17+2\) and \(E\le10\).

## No deep triple and no star

All the caps for (A) hold. Repeated exceptional pairs are disjoint:
if they meet, their union triple has \(h\ge4\), contradicting the
join obstruction. Each forbids its five distinct upper triple slices,
so \(t\le d-5r\). Thus the slope is nonnegative if \(d\le16\).
If \(d=17\) then all fours are present. Two repeated missing triples
sharing a pair would join into a present four with \(h\ge4\).
The repeated triples consequently use disjoint sets of internal
pairs, so at most \(21/3=7\) triples repeat. Since \(r\le3\),
\(t\le\min(7,17-5r)\) makes the slope positive. This includes
the possibility of two missing fives in the no-deep case.

## A star

The star centre \(x\) is the only singleton that can fail to lie in
a present triple, and the exceptional pairs are exactly the six
through \(x\). There is no deep triple or missing five. At most two
fours are missing, so \(h(\{x\})\ge4\). If its avoiding slice does
not repeat, charge an extra 3 to (A) to cover this one low trace
that may lack the usual singleton cap. In this case \(r\le1\),
\(E=6\), and the constant even with the extra charge is at least
\(32-2-3\cdot17/5-6-3=54/5\). The same triple-packing argument
as above gives a nonnegative slope.

If the centre repeats, it is absent from \(P\) because its presence
would give \(h\ge5\). The only possible avoiding traces of rank at
most three are the empty trace, the centre and triples of the form
\(F\setminus\{x\}\) for a missing four \(F\ni x\). Otherwise a
member would join with the upper member of a comparable pair
at the centre into a three-member chain below at least four
source-containing members. There are at most two such triples.
The empty trace costs at most 1, the centre costs at most
\(M_L(2,1)-2\le2L+1\), and the two triples cost at most
\(2(L/4+1)\). The large traces contribute the usual gain and at
most two four-omission charges, so
\[
 \Psi\ge 67+4L-2-1-(2L+1)-2(L/4+1)=61+3L/2>0.
\]

## A present deep triple

The four deep fours and twelve side triples are missing. At most
one additional large trace can be missing, so \(d\le13\), \(a\le5\)
and \(f\le1\). The present deep triple \(T_0\) has \(h(T_0)=4\).
Use \(D=d+1\) in (A) because \(T_0\) behaves like an extra missing
triple for the count of low traces outside the antichain, and for
its avoiding score. The rank-three omission charge itself is
zero. The only pairs that need the exceptional-pair cap are the
three inside \(T_0\). Every other pair has at least two mixed triple
extensions before the single additional omission, and every
singleton lies in a present nondeep triple. Two inside pairs
cannot repeat together because their union is \(T_0\), with \(h=4\).
Each repeated pair empties its four side slices and the \(T_0\)
slice, giving \(t\le D-5r\). The constant in (A) is at least
\(32-5-2-3\cdot14/5-3=68/5\), and the slope is at least \(1/2\).

## A missing deep triple with a short slice

The rank-three short-slice bound applies to \(T_0\) as well.
There is no star. Each lower pair that is exceptional forbids
at least four upper triple slices when repeated. Two repeated
pairs only intersect if their triple union is \(T_0\); the four
other forbidden triples above one pair then differ from the four
above the other pair. Consequently \(t\le d-4r\). Here \(d\le13\)
because \(a\ge4\). The slope in (A) is at least \(3/4\) and its
constant is at least 3.

## A missing deep triple with a tall slice

Write \(J=I\setminus T_0\). Use the weights \(2,1,1/L\) on
\(T_0,J,\Lambda\), unless applying one of the separate C1 or C2
proofs. For a trace \(T\) write
\[
 c(T)=2(2|T\cap T_0|+|T\cap J|)-9 .
\]
Its source-containing score is \(c(T)\) and an avoiding member
scores \(c(T)-2\mu/L\). The full cube of source traces would
contribute 128. The avoiding top and co-leaf maxima give \(11L+9\).
The thirteen mandatory omissions charge \(3+4\cdot5+8\cdot1=31\).
Other omitted low traces are accounted for with their slice costs.

When the chain of three avoiding members in \(B_{T_0}\) is joined
with an avoiding member whose trace has a new point, the resulting
four-chain forbids any join trace with \(h\ge3\). If the join adds
one point of \(J\) then its trace lies below a present five, six and
\(I\). If the join adds two points of \(J\), its five-trace has
\(h\ge3\) whenever that five is present. These facts give the
restrictions used in the two cases below.

### All fives present

Every avoiding trace not contained in \(T_0\) has at least three
points of \(J\). If a four of this form is missing, it is \(J\)
or a four with one point of \(T_0\) and three points of \(J\).
Its missing subtriples number at least three, and none is a
mandatory hole of the deep-triple pattern. These four extra
omissions exhaust the budget, giving C1 or C2.
[Both tall C1](seventeen-c1.md), [short-slice C1](seventeen-c1-short.md),
[both tall C2](seventeen-c2.md), and [short-slice C2](seventeen-c2-short.md)
exclude those configurations.

Otherwise \(J\) and the twelve fours of type \((1,3)\) are
present. At most one \(J\)-triple can repeat since the join of
two distinct ones gives the present four \(J\). The other four
or triple holes each score at most 3, so the source contribution
before small omissions is at least \(128-31-4\cdot3=85\).
At most three pairs inside \(T_0\) may be exceptional. Use the
following costs from the earlier short-slice bounds.

| Traces | Cost bound |
|---|---:|
| Empty trace and three \(T_0\) singletons, including their low omission terms | \(8\) |
| Three \(T_0\) pairs, including their low omission terms | \(3(9L/8+3)\) |
| Four \(J\)-triples, at most one repeated | \(3L+20\) |
| \(J\) | \(9L/8+3\) |
| Twelve fours of type \((1,3)\) | \(12(L/8+1)\) |

For the first row use the height-one cap when the trace is
absent and the empty-slice cap when present. For the pairs,
\(c=-1\) and use \(M_L(1,2)\). For the \(J\)-triples,
\(c=-3\), a singleton costs at most 5, and the one possible
repeated slice costs at most \(M_L(3,2)\le3L+5\).
For \(J\) and the mixed fours, use \(M_L(1,2)\) and
\(M_L(-1,2)\), respectively. The \(T_0\)-slice and all other
allowed avoiding traces of rank at least five have nonnegative
scores term by term. The net margin is at least
\(85+(11L+9)-(9L+52)=42+2L\).

### A missing five

Any missing five \(V\) must contain \(T_0\). If it did not,
its four sub-four holes would all be new, and together with
\(V\) would exceed the four remaining omissions. Write
\(V=T_0\cup K\) where \(|K|=2\). Exactly two mandatory
deep fours lie in \(V\), so at least two further missing fours
of type \((2,2)\) are needed inside it. Each such four contains
two side triples and two mixed triples. To have three missing
subtriples, each needs at least one mixed triple hole. With
only four additional omissions, the two further fours and
the five use three, leaving exactly one such mixed hole. The
two fours correspond to distinct \(T_0\) pairs, so the only
mixed triple they can share is \(K\) plus the common point of
the pairs. This describes all the omissions. In particular
there is no second missing five.

The four additional omissions charge \(2\cdot3-1+7=12\),
so the source contribution before small omissions is again
85. Only the allowed traces with \(J\)-part exactly \(K\)
are new relative to the previous case. Their pair \(K\)
lies below a present \(J\)-triple and costs at most 2 after
its low omission term. Exactly one of their three mixed
triples is missing. It has \(h\ge4\) through a present
four of type \((1,3)\), and the other two have \(h\ge5\).
At \(c=-1\) their total cost is at most \(9L/8+9\).
The new fours and the five \(V\) have \(c\ge3\), and
each of their avoiding members has nonnegative score.

There are at most two exceptional pairs in \(T_0\), since exactly
eight side triples are missing. Only pairs in \(T_0\) can be
exceptional: any other pair is in a present mixed triple or a
present \(J\)-triple. The three \(T_0\)-pairs therefore cost at
most \(2(9L/8+3)+2\). All four \(J\)-triples are present and cost
at most 20 in total. Keep the earlier charges for \(J\), the
twelve fours, the empty trace, and the three \(T_0\) singletons.
The total cost is at most \(6L+62\), and the margin
\(85+(11L+9)-(6L+62)=32+5L\) is positive.

Each case contradicts the relevant weighted frequency inequality.
This excludes budget seventeen. The first unexcluded seven-isolate
budget is eighteen, with the general height-six problem still open.

## Exact finite replay

Run `python3 -B replay-seventeen-total.py` in this directory.
It checks the local overlap bounds, the classification of extra
four holes at a deep triple, the missing-five equality cases,
and the exact rational margins. The [receipt](seventeen-total-replay.txt)
pins the source and output. The separate C1 and C2 proofs link
their own replays.
