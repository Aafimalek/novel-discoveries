# Exactly five isolates: exclusion of the all-pair design

**Independently audited written proof; not checked end to end in Lean.**
In a weak ground-minimal no-strict-majority family of height at most
six with exactly five isolates and at least two sources, the
omitted-star pair design cannot consist entirely of pairs. Along
with the earlier deficit bound, quad exclusion and triple exclusion,
this excludes the multiple-source exactly-five case. The written
one-source census and its two profile exclusions cover one source;
at zero sources the ground consists of the five isolates and the
small-ground result applies. This synthesis does not establish the
unrestricted height-six conjecture.

## Baseline and support with at least four sources

Write k for the number of sources, I for the five isolates, and
Q=binom(k,2). First suppose k≥4. A multileaf source would give
n≥2k+6 and n+k≥18, whereas the checked multileaf bound with a
second source gives n+k≤2+5+binom(5,2)=17. Thus the stars are
unary, disjoint, and each consists of a source and its chosen leaf.
There are n=2k+5 ground points.

For anchors p,q their omitted block is exactly {p,q}.
The usual pair-avoidance fiber F(p,q) has nominal retained
support of size m=k+3 (k−2 exterior centers and five isolates).
No nonomitted center is absent from a raw pair maximum.
The baseline lower and upper are

    Q+k+7 ≤ |F(p,q)| ≤ H(m)=Q+4k+7,
    H(m)=1+m+binom(m,2).

Indeed the checked witness bound is
n+k+W−1, where W=binom(k−2,2) counts blocks avoiding the two
anchors. The cap is the height-three Sauer bound on the
cardinality-preserving compressed family. Thus initial slack
(upper minus baseline) is 3k.

Complement the compressed family within its true support, of size
u≤m. Its nonempty minimal closed members, or atoms, are disjoint.
If there are a atoms, the checked rank-two bound is
1+u+binom(a,2)≤1+m+binom(a,2). The loss in the upper bound
when a≤m−3 is at least

    binom(m,2)−binom(m−3,2)=3m−6=3k+3,

so every pair fiber initially has a≥m−2.

## Isolate-only atoms give new members omitting two stars

Choose a representative from every atom, choosing a center
coordinate whenever that atom contains one. Distinct atoms
have disjoint representatives. Exactly the isolate-only atoms
receive isolate representatives. At most m−a nominal coordinates
are not representatives (including any absent from the true
support). Therefore at least 5−(m−a) atoms consist wholly of
isolates. A given isolate-only atom J is a nonempty relative
omission, and has an actual lift: delete exactly J from the raw
pair maximum. All stars outside its omitted pair stay present,
so this is a proper member of the original family omitting
exactly those two stars. There is no dependence on the maximum
having full isolate support: newly deleted J is contained in the
true support, and any isolates already absent remain absent.
Different atoms give different actual proper submembers, because
their different nonempty deletions are from that same maximum.

For fixed anchor pair p,q, take these members for each exterior
unordered pair {r,s}. There are W=binom(k−2,2) such pairs. Every
one of these members contains both anchor leaves, because only
the r and s stars are omitted. They can be counted in addition
to every baseline witness. The distinctions are:

* Ground has no omitted star. A one-point avoiding maximum
  cannot omit both distinct chosen leaves of r,s. Chosen leaves
  are terminal (force no different point), and if such a leaf
  is absent from the maximum avoiding v, that leaf forces v,
  hence equals v.
* Every source-witness maximum in the baseline contains all
  leaves. In contrast each new member omits two leaves.
* The unique canonical pair maximum with omitted block {r,s}
  is the one which strictly contains each new submember.
  All other pair maxima have a different omitted block.
* Different exterior pairs omit different chosen leaves. Within
  one pair, atom deletions are already distinct.

Every extra member may be transferred as part of the containing
count. If s_p,s_q are the two anchor leaves, inclusion–exclusion
on the whole family G gives the exact difference

    #neither − #both = |G| − f_G(s_p) − f_G(s_q) ≥ 0.

Thus the lower bound increases by the full size of the disjoint
extra collection; no set mapping between the two fibers is
asserted. The same transfer also counts the one-star witnesses
below, simultaneously with all baseline and two-star witnesses.

## Bootstrap to contradiction

Initially a≥m−2, giving at least three new members per exterior
pair. At every anchor the slack is therefore at most 3k−3W.
It is strictly less than 2m−3=2k+3 because 3W>k−3 for k≥4.
If slack is negative there is already a contradiction. Otherwise
the atom-sensitive cap gives a≥m−1, since losing two atoms costs
2m−3. Consequently at least four isolate-only atoms per pair
now give at least 4W two-star witnesses at each fixed anchor.

In addition, every pair now has a strong absolute-hole list,
in the precise sense of the earlier five-isolate triple
exclusion. For clarity: if true support is full then at least
four isolate singletons occur, or three occur and the remaining
two form one double atom. If true support is short by one isolate
z, all true-support atoms are singleton; the list contains {z}
and every {z,w}. No other support case is possible when a≥m−1.
Any two such lists give at least three distinct nonempty
intersections: two short lists give the two missing points and
their pair if different, and agree if equal; one short list
recovers every full-list singleton; two lists with at least
four singletons share at least three. If a full list has exactly
three singletons and a double, its double recovers two
nonshared singletons of a list with four singletons when needed.
When both full lists have exactly three, two common singletons
give a third from intersecting the doubles, while one common
singleton permits each double to recover the other's two
unshared singletons.

For any exterior source r choose two distinct partners. Their
ordinary anchor blocks meet exactly in r, so unioning two lifted
members yields a mixed omission of only the r star plus the
intersection of their absolute isolate holes. The three distinct
nonempty intersections supply three actual witnesses per r.
These are disjoint from two-star witnesses by the number of
omitted stars, and from the baseline by the checked mixed
distinctness: they omit exactly one whole star and a nonempty
isolate hole, so are neither the ground, a canonical single-point
avoider, an all-leaf source witness, nor any canonical pair
maximum. Different sources and holes give different members.
The count increases by at least

    4W + 3(k−2).

For k≥5, W≥3 makes this exceed the original slack 3k.
For k=4, the new count is 10 and leaves slack only 2 < m−1=6.
The refined atom bound forces a=m, hence full support and all
singleton atoms. The only exterior pair now gives five distinct
proper two-star deletions. Each of the two exterior sources has
two partner blocks with all five singleton holes, giving five
one-star omissions per source. The resulting 15 disjoint extra
witnesses exceed the original slack 12.

## Small k, including a multileaf source without an FC assumption

With zero sources or two or three unary stars, ground sizes are
5,9,11, respectively. The Vučković–Živković 12-element theorem
applied to the family enlarged by the empty set gives some point
in at least half of the enlarged family, hence strictly more than
half of the original. The extra empty set changes no point
frequency.

Suppose a multileaf source and a second source occur. Anchor at
that multileaf source (one of its leaves) and a second source
(one of its leaves). The checked
`cross_pair_top_subset_isolated_of_multileaf` says that raw
pair maximum is entirely supported on the five isolates. Thus
every chosen leaf is absent, and its omitted block is the whole
source set. Under the all-pair assumption this forces k=2.
If n≤12 use the same theorem just cited. If n≥13, the general
checked pair-fiber witness bound, without assuming unary
stars, yields n+k+W−1=n+1≥14 in that raw fiber: k=2 and W=0.
On five isolate coordinates, the singleton threshold is
1+5+binom(4,2)=12. The rank-two atom bound forces full
support and every co-singleton, which are actual rank-four
isolate sets. The full five-set is the raw top. The ambient
family contains no singleton or pair: if it contained A of
size one or two, every nonempty slice over its exact outside
trace contains full A by union with A. The full trace offsets
the possible empty trace, all middle traces have zero score
2|T|−|A|, and the outside-empty slice is strictly positive
because the ambient family is empty-free. This contradicts
the weak half bound. Hence at least eight of the raw fiber's
members are isolate triples (only six subsets have rank ≥4).
The already audited five-isolate rank-score argument in the
small k=3 triple proof applies: at least seven actual isolate
triples and all rank-four isolate sets force nonnegative
score in each outside-isolate slice, and strictly positive
score in the slice with no outside point because no traces
of sizes 0,1,2 occur there. Positive total gives a strict
majority isolate. Thus no separate FC(3,5) theorem is needed.

## Reusable bound with h isolates

For h≥3 isolates and unary stars in an all-pair design, nominal
m=k+h−2 and lower n+k+W−1=Q+k+h+2. Subtracting this lower bound
from H(m) gives nominal slack

    (h−2)k + h(h−5)/2.

Losing h−2 atoms from m would leave a≤k and cost
(h−2)k+(h−2)(h−3)/2, exactly three more than this slack.
Thus a≥k+1, and the representative count gives at least
h−(m−a)≥3 isolate-only atoms. The two-star count transfers
exactly as above, giving the necessary inequality

    3 binom(k−2,2) ≤ (h−2)k + h(h−5)/2.

For h=6 this excludes k≥8: at k=8 the two sides are 45 and
35, and the difference increases at each further k. This result
does not treat other six-isolate block designs.

Checked prior tools used here include
`leaf_pair_count_with_blocks`, `terminal_pair_avoidance_extra_noncanonical`,
`both_count_le_neither_count`, the true-support atom bound,
`raw_pairMax_sdiff_mem_of_isolate_atom_omission`, and checked
general-block complement/intersection identities. The extra
two-star injection, bootstrap, synthesis and rank-score argument
are written deductions, not an end-to-end Lean claim.
