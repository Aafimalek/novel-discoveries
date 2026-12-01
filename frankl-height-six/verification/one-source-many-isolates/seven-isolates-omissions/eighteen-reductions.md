# Reducing the seven-isolate budget of eighteen to two shapes

Assume the [one-source hypotheses](../README.md) for a weak ground-minimal
counterexample of height at most six with exactly seven isolates, (Lge5)
leaves, and at most eighteen missing source-containing traces of
rank at least three. The deep-triple slice has height three, all
fives are present, and the large omissions consist of a C1 or C2
budget-seventeen pattern with at most one additional triple or four
omission. This is a written reduction with exact finite checks.

Use (d,a,f) for the missing triples, fours and fives. The notation
for (h(T)), the chain cap (H), the slice bounds (M_L), and the
top contribution is that of [the twelve-budget proof](twelve-omissions.md).
Write (A) for the [leaf-weighted antichain bound](sixteen-omissions.md#the-antichain-bound).
Its constant is at least (32-20-10=2) when the usual caps hold:
(a+2f+3d/5le18+fle20) and (Elelfloor 3d/5floorle10).

## Closure and overlap

A missing five requires four missing fours and six missing triples
within it. Three missing fives would require at least nine distinct
fours because each pair shares at most one. The first two already
need at least eight distinct triples because their intersection
has at most four triples. These omissions, including the three fives,
would total at least twenty. Hence (fle2), and every present four
has a present five-extension.

At most one triple is deep, meaning all its four-extensions are
missing. The region of a deep triple (T), consisting of (T)
and the twelve triples meeting it in two points, contains at least
nine missing triples. For two deep triples meeting in at most one
point, the two four-shadows are disjoint and their triple regions
share at most four triples. This already exceeds eighteen. If
they meet in a pair (p), the combined four-shadow contains seven
fours and their triple regions share seven triples. To fit the
budget, both deep triples and all seven common-region triples
would be missing, with only eleven missing triples in total.
For each of the three points (x) outside the two triples, the
common-region hole (p+x) and the deep triple itself provide
only two triple holes in its missing four over (x). Each of the
two fours needs a further side hole. These six side holes are
distinct and outside the common region, so eleven cannot suffice.

## No deep triple, or a singleton star

In the absence of a deep triple and a star, the usual caps
for (A) apply with (tle d-5r), where (t) counts repeated
missing triples and (r) repeated exceptional pairs. The repeated
exceptional pairs are disjoint, so (rle3). For (dle16) the
slope (4-t/4-r) is nonnegative. For (dge17) there is at most one
missing four (F). Repeated triples may share a pair only when their
union is the missing four, by the three-member avoiding join
obstruction. If (qle4) of the repeated triples lie in (F),
the repeated triples occupy (3t-inom q2) distinct pairs.
Each duplication is one pair shared by two distinct triples in
(F), and no pair occurs three times. Thus (tle9), also valid
if (F) is absent from the list of holes. The slope is now
nonnegative for (r=0,1) by (tle9), and for (r=2,3) by
(tle18-5r). Equation (A) is strictly positive.

For a star at (x), all fifteen triples through (x) are missing.
Two stars would require twenty-five missing triples. A deep triple
with a star would require at least nineteen omissions. A missing
five with a star would cost at least (15+11-6=20). Thus (f=0)
and (ale3). The exceptional pairs are exactly the six through
(x), since every other pair has four triple-extensions outside
the star and there are at most three other triple holes. If the
centre does not repeat, the budget-seventeen argument adds a
cost of at most three to (A), whose constant is then at least
(32-3-54/5-6-3=46/5). The preceding slope proof carries over.

If the centre repeats, it is absent and the only possible low
avoiding traces are the empty trace, the centre and triples
(F-{x}) for missing fours through (x), by joining with the
comparable pair in the centre slice. There are at most three such
triples. The old height-two bounds give
[
  Psige67+4L-3-1-(2L+1)-3(L/4+1)=59+5L/4>0.
]

## A present deep triple or a short deep-triple slice

A present deep triple (T_0) forces four fours and twelve side
triples to be missing. At most two extra omissions are possible.
There is no missing five: at most two of its four holes could
be mandatory, so the remaining two fours and the five would need
three extra omissions. Each pair outside (T_0) has at least
three triple-extensions outside the side holes. Thus only the
three internal pairs need the exceptional-pair cap. A repeated
internal pair empties (T_0) and its four side slices, and its
union with another internal pair has (h=4). With (D=d+1le15)
as in the budget-seventeen proof, this gives (tle D-5r).
The constant in (A) is at least (32-6-9-3=14), and its slope is
at least (1/4).

If (T_0) is missing and its avoiding slice is short, (A) still
holds. Every pair has a nondeep extension. Each repeated
exceptional pair empties at least four nondeep triple slices,
and two repeated pairs can overlap only when their union is
(T_0). Outside (T_0), the forced empty triple slices for
different repeated pairs are disjoint. Therefore (tle d-4r);
since (dle18-4=14), the slope is at least (1/2).
The constant is at least two.

## A tall missing deep-triple slice

Now (T_0) and its four four-extensions are missing, as are at
least two of the three side triples over each of the four outside
points. Select eight such side holes, obtaining thirteen mandatory
omissions. Write (J=I-T_0). Use the weights of the
[budget-seventeen tall-deep argument](seventeen-omissions.md#a-missing-deep-triple-with-a-tall-slice),
so the source baseline is 128 and the selected thirteen
omissions cost 31. A three-chain in (B_{T_0}) excludes every
avoiding trace with one (J)-point, and every trace with exactly
two (J)-points whose union with (T_0) is a present five.
The thirteen permitted fours in the branch with no missing five
are (J) and the twelve containing three (J)-points.

If there is a missing five, it must contain (T_0). Otherwise
its four missing fours are beyond the selected mandatory fours,
using all five extra omissions together with the five itself.
Each such four contains at most two of the mandatory triples,
so it would require an additional triple hole. A missing five
containing (T_0) uses two additional fours of type ((2,2)),
each needing a mixed triple hole. Two such fives have different
(J)-pairs and would use at least four additional fours and two
fives, exceeding the five extra omissions. Hence the unique
missing five is (T_0cup K), where (|K|=2).

Select two of its required extra fours. They require at least
one mixed hole. If they require distinct mixed holes, the first
one contributes omission score (-1) and the second can be
treated as the one remaining extra hole. The five, two fours and
the first selected mixed hole together cost (7+2cdot3-1=12).
Any remaining hole costs at most three. The large-trace source
score is therefore at least 82. There can be no missing permitted
four: it would need three missing triples outside the mandatory
thirteen omissions, and at most one of those can come from the
selected mixed hole. The possible (J)-triple omission costs at
most (3L+20) in total over all four (J)-triples. At most two
internal pairs are exceptional because the three would need all
twelve side triples missing, and at most nine can be missing.
The two-point trace (K) lies under a present (J)-triple,
as the two extensions cannot both be missing. With exact
(J)-part (K), at most two of the three mixed triples can
be missing. The other permitted traces of rank at least four
with exact (J)-part (K) have nonnegative avoiding scores.

The budget-seventeen slice costs now give the following upper
bounds, including low source-omission terms.

| Traces | Total cost |
|---|---:|
| Empty trace and the three singletons in (T_0) | (8) |
| Three internal pairs | (9L/4+8) |
| Four (J)-triples | (3L+20) |
| (J) | (9L/8+3) |
| Twelve permitted mixed fours | (3L/2+12) |
| The pair (K) | (2) |
| Three mixed triples with (J)-part (K) | (9L/4+9) |

For the last row each missing triple has (hge4) through a
present permitted four, so costs at most (9L/8+3); each present
one costs at most three. With the contribution (11L+9) at the
top, the lower bound is (29+7L/8>0).

If all fives are present and all thirteen permitted fours are
present, the no-missing-five budget-seventeen costs (9L+52)
still apply, with one extra omission costing at most three on
the source side. This gives (82+11L+9-(9L+52)=39+2L>0).

Finally, if a permitted four (R) is missing, three of its
triples must be missing, all outside the selected thirteen
omissions. Two distinct permitted fours would need at least
five distinct triple holes and two four holes, beyond the
five extra omissions. Hence there is one such (R): either
(R=J) (C1), or (R={u}cup Q) for (uin T_0) and a
(J)-triple (Q) (C2). Selecting three missing subtriples
gives the corresponding budget-seventeen pattern, with at most
one further triple or four omission. The [C2 extension](eighteen-c2.md)
is excluded separately, and the [budget-eighteen proof](eighteen-omissions.md)
closes the C1 extension.

Run `python3 -B replay-eighteen-reductions.py` for the exact finite
counts and score checks. [Replay receipt](eighteen-reductions.log).
