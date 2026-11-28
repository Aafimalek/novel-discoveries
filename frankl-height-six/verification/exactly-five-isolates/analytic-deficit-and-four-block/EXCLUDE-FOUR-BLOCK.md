# Exactly five isolates: no four-source omitted block

**Written proof only.** Assume an actual finite union-closed family
of nonempty sets, of height at most six, is a weak ground-minimal
counterexample (every point has frequency at most half). Suppose
there are exactly five isolates and at least two forcing sources.
Then no omitted-star block has size four. This concerns the
multiple-source case and does not exclude the triple-only cases.

## Previously established inputs

Use the five-isolate maximum-deficit-two result and its optional
sharpening (the [earlier note](../theorem-note.md)).
The latter shows there is no **good pair**: two exact-deficit-two
sources with an ordinary two-point anchor block and four independent
exterior group identifications. It applies without assuming unary
stars or a quad. In the present proof we only use the absence of a
good pair, not its stronger low-loss inequality.

We also use the following previously proved actual-family facts.
Let k count sources, n the ground size, Q=binom(k,2), N the block
count and d_v=k−1−g_v the source degree deficit. For anchors p,q the
actual pair-avoiding fiber has lower bound

    N+k+7+d_p+d_q

before any additional mixed witnesses. This follows from n≥2k+5
and the witness count using the source maxima, the block maxima
whose omitted blocks avoid p,q, and the canonical maxima. A family of
extra valid mixed witnesses increments this bound by its cardinality.

When retained representatives of an actual pair fiber are linked
as in its block design, select one representative per forced group.
Identifying coordinates preserves the family cardinality,
union closure and height at most three of the compressed fiber.
The nominal support is the remaining source-group coordinates
plus five isolates. Write H(m)=1+m+binom(m,2). At nominal size m,
the fiber has cardinality at most H(m). If its size exceeds
1+m+binom(m−1,2), the true compressed support has size m and all
singleton relative omissions occur: otherwise either support loses a
coordinate or the rank-two complement family has at most m−1 atoms.
The isolate-only omissions lift to deleting the same physical isolate
from the raw maximum, because no dropped representative is isolated
and links occur only between source coordinates. This was established
in the checked linked quotient and true-complement atom tools;
the proofs use no four-isolate hypothesis.

For unary stars each raw pair maximum has complement the union
of whole stars of its omitted block, plus its absent isolates.
Consequently, if two anchor blocks meet only in r, both raw tops
contain every isolate and both have the raw deletion of an isolate x,
unioning those two deletions gives exactly the complement of the
star of r and the isolate x. This is the generic mixed union lemma.
Such omissions for different pairs (r,x) are distinct. For a fixed
p,q, any with r outside {p,q} contains both anchor leaves and is
disjoint from the original source and block witness classes in the
count, because it omits exactly one whole star and at least one
isolate. It also differs from the canonical top and single-point
maxima: a missing isolate would make that isolate the single-point
target, whose avoider omits only that isolate. These are the checked
mixed counting hypotheses.

## Structure around a quad

Assume a quad C exists. All stars are unary. Indeed, k≥4, and a
multileaf center with a second source would imply
n+k≤2+5+binom(5,2)=17 by the checked multileaf bound, whereas a
multileaf would give n≥2k+6 and hence n+k≥18.

Every vertex in C has deficit exactly two, and no other nonpair
block meets C, by the incident excess identity. If a source q
outside C also had deficit two, choose p in C. Their anchor block
must be an ordinary pair: another nonpair meeting C is impossible.
The three mates of p in C form a linked group contributing two
identifications. The q-side provides either another three-mate quad
group or two disjoint two-mate triple groups, contributing two more.
All these q-side groups are disjoint from C. This is exactly the
checked quad four-drop construction and makes p,q a good pair,
which is impossible by the prior five-isolate sharpening. Thus
every exterior source has deficit at most one. In particular C is
unique, and all triples are vertex-disjoint and exterior to C.
If t counts them, then 3t≤k−4 and N=Q−5−2t.

### At least one exterior triple

For any p in C and q in an exterior triple T, the anchor block
is ordinary. The linked mate groups have sizes three and two,
disjoint; their three independent identifications leave nominal
support m=k−2−3+5=k. The pair-fiber lower and upper are

    Q+k+5−2t ≤ |F(p,q)| ≤ H(k)=Q+k+1.

Here d_p=2 and d_q=1. By 3t≤k−4 the lower is strictly above
1+k+binom(k−1,2)=Q+2, so all raw singleton isolate deletions
are available at every such cross pair. Each r in C can use two
distinct partners from any exterior triple; each r in a triple can
use two distinct partners from C. In both situations the two
ordinary anchor blocks meet only in r, so r supplies five mixed
omissions, one per isolate.

Fix a cross anchor p,q. Among the 4+3t eligible sources, 3t+2
are outside the anchors. The 5(3t+2) extra mixed witnesses exceed
the available slack 2t−4 between the displayed upper and lower, a
contradiction.

### No exterior triples, and at least one exterior source

Now N=Q−5. For p in C, q outside, the anchor block is ordinary
and only p's three-mate group needs to be merged. Two
identifications give nominal support m=k+1, and the lower is
Q+k+4 (deficits 2 and 0). For a pair of anchors inside C,
the omitted block is all of C, so retaining all exterior sources
and the five isolates again gives nominal m=k+1. The lower there is
Q+k+6 (deficits 2 and 2). Both bounds exceed the singleton threshold
1+(k+1)+binom(k,2)=Q+k+2.

Every r in C can use one inside and one outside partner; the
omitted blocks C and {r,q} meet just in r. Every exterior r can
use two distinct quad partners, with two ordinary blocks meeting
just in r. Thus all sources supply five mixed omissions. At a fixed
cross anchor the extra count is 5(k−2), while its nominal Sauer cap
H(k+1)=Q+2k+2 has slack only k−2 over Q+k+4. This is impossible.

### The quad is the entire source set (k=4)

For anchors in C, all four stars are omitted from the raw pair
maximum, so the entire corresponding avoidance fiber is supported
on the five isolates. The lower bound is 16. We first note that
an ambient weak counterexample cannot contain a one- or two-set A.
Split it into slices with fixed outside-A trace. In each nonempty
slice the full A trace occurs by union with A. For |A|=1 or 2,
the sum of 2|T|−|A| over isolate traces T in that slice is
nonnegative: the positive full trace offsets the possible empty
trace, and any middle traces have coefficient zero. The slice with
empty outside-A trace contains A but cannot contain the empty set,
so its sum is strictly positive. This would make some point of A
occur in more than half of the ambient members.

There are exactly 16 subsets of the five isolates of size at least
three. Thus the lower bound of 16 forces every such subset into
the raw pair fiber, including all ten isolate triples. Now slice
the ambient family by exact outside-isolate trace. If an isolate
trace T belongs to a slice, every superset S of T with |S|≥3 belongs
to that same slice: union its physical set first with a triple in
S and then, if necessary, with further triples within S whose
union is S. Each of those triples is an actual ambient member
contained entirely in the isolates. For j=0,1,2, count containments
from the slice's j-subsets to their (5−j)-supersets. Each j-subset
has all binom(5−j,j) such supersets in the slice, and each
(5−j)-subset can contain at most binom(5−j,j) j-subsets.
Therefore the slice has at least as many (5−j)-traces as j-traces.
Pairing complementary ranks shows that the sum of 2|T|−5 in every
slice is nonnegative. For the slice with empty outside trace it is
strictly positive, since it contains every size-at-least-three
subset and has no empty set, singleton or pair. Summing over slices
makes some isolate occur in strictly more than half of the family,
contradicting the weak bound.

This exhausts all quads. The separate configurations of triples and
ordinary pairs remain open here. The actual input endpoints used
include `multileaf_center_isolated_bound_with_sources`,
`quad_and_outside_deficitTwo_four_drops`,
`quad_and_triple_three_drops`,
`transitiveLinkedDeletion_pair_full_isolate_omissions`,
`mixed_singleton_of_raw_deletions_intersecting_blocks`, and
`leaf_pair_count_with_blocks_and_mixed`. Lean checks the final arithmetic after the mixed witnesses in both larger cases. The full case assembly and the final five-set slice count are not kernel-checked.
