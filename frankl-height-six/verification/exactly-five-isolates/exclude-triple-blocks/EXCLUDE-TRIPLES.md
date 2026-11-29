# Exactly five isolates: exclusion of triple blocks

**Independently audited written proof; not formalized in Lean.** In a
weak ground-minimal height-six counterexample with exactly five
isolates and at least two forcing sources, there can be no triple
omitted-star block. This uses the earlier exact-five deficit bound,
no-good-pair theorem and quad exclusion. Thus the only remaining
multiple-source block design is the all-pair design; that design is
not excluded by this proof.

Let k be the number of sources, Q=binom(k,2), N the block count and
S=Q−N. Let d_v be the degree deficit of a source. Every block has
size two or three; every d_v counts its incident triples and is at
most two. Distinct blocks share at most one source. The existing
pair-fiber lower bound for anchors p,q is

    Q−S+k+7+d_p+d_q.

Any extra mixed witnesses indexed by an exterior source and a
nonempty isolate hole add to this lower bound. A nominal quotient
with m coordinates has cap H(m)=1+m+binom(m,2); we call upper minus
lower the nominal slack. One can retain one coordinate per forced
component of linked exterior sources, and retain all physical
isolate coordinates. The checked transitive quotient preserves
union closure, size and the no-four-chain condition. Its true
support may omit isolate coordinates, but all retained nominal
source coordinates occur (every nonomitted source is in the raw
fiber maximum).

For k≥4 all stars are unary. Otherwise the multileaf bound would
give n+k≤2+5+binom(5,2)=17, but n≥2k+6 would give n+k≥18. The
checked general-block complement and intersection identities give
the following mixed-union formula. The actual complements of the
two raw members are the unions of the stars of their omitted blocks
and their respective absolute isolate holes J,K. The complement of
their union is the intersection of these complements. Since unary
stars are disjoint from each other and from the isolates, when the
blocks meet exactly in r the intersection is the full star of r
together with J∩K. If this isolate hole is nonempty, the union is a
valid extra mixed witness at fixed anchors neither of which is r.
Different source-hole pairs give different actual members. This
written use of the complement identities allows nonsingleton and
pre-existing holes; it does not require the separately checked
singleton/full-support wrapper.

## The exact omission lists

Complement the quotient family inside its true support of size u.
The resulting intersection-closed rank-two family has a atoms,
with cardinality at most 1+u+binom(a,2). Its atoms are disjoint.
A singleton atom in this complement supplies a relative co-isolate
deletion in the quotient; so does a double atom consisting solely
of isolates. The empty omission is available at the maximum. Each
such omission lifts to deleting *precisely the same physical
isolates* from the raw pair maximum: the quotient deletes only
source representatives, each with a retained linked source twin.
Restoring a deleted source never interacts with an isolate deletion;
the original compressed trace, and then the actual raw member, are
recovered by the checked transitive-quotient and isolate-lifting
lemmas. If the maximum already misses some isolates, the absolute
hole is those missing isolates together with the relative omission.
We use only these isolate-only relative choices.

When the slack is less than 2m−3, the atom count is at least m−1,
because H(m)−[1+m+binom(m−2,2)]=2m−3. Call these omission lists
strong. If u=m, at most two coordinates can fail to have singleton
atoms: the excess u−a is at most one, so either there is one
uncovered coordinate or exactly one size-two atom. Thus at least
four isolate singletons occur, or three occur with the other two
forming a double atom. If u=m−1, all true-support atoms are
singletons, and the absolute list contains {z} and every {z,w},
where z is the missing isolate and w is any other isolate. No
other support case is possible.

Any two strong lists give at least three distinct nonempty
intersections. A short-support list recovers every singleton of
a full-support list, by taking {z} or {z,w}; two short lists with
different missing isolates z,w give {z},{w},{z,w}, and if their
misses agree their whole listed families agree. For two full lists:
if both have at least four singletons, they share at least three.
If one has exactly three singletons and its double atom, and the
other has four or more singletons, intersect the latter singletons
with either a matching singleton or the double to recover all of
them. Finally, if both have exactly three, at least one singleton
is common. If exactly two are common, the intersection of their
complementary doubles gives a third singleton. If exactly one is
common, each double contains the other's two unshared singletons.
This proves the claim. It also shows that a full five-singleton
list and a strong list yield at least three distinct *singleton*
intersections.

When slack is less than 3m−6, similarly a≥m−2. Call these lists
weak. With full support, at most four coordinates lack singleton
atoms: a nonsingleton atom of size s uses s−1 surplus slots and has
s≤2(s−1), and each uncovered coordinate uses one more slot. Thus
at least one isolate singleton occurs. With short support the
absolute hole of the raw maximum is already nonempty, since
only an isolate coordinate can be absent. Hence each weak list
contains a nonempty hole. Among six weak lists, choose a point
from one nonempty hole per list. Some two choices repeat among
five isolates, yielding a nonempty intersection from two lists.

## Disjoint triples

Let there be t≥1 mutually disjoint triples, so S=2t, 3t≤k.

If t≥2, anchors in distinct triples omit their ordinary anchor pair
and merge their two disjoint mate pairs, giving m=k+1 and slack
k+2t−7<2k−1. These lists are strong. A triple source can use any
two partners from another triple, giving three mixed witnesses.
An exterior (regular) source has ≥6 choices of triple partners.
Each such anchor pair omits its ordinary block and merges one
mate pair, giving m=k+2 and slack 2k+2t−4<3k. These lists are weak,
so two of them have intersecting holes, yielding one mixed
witness for every exterior source. For fixed anchors in distinct
triples, the extra count is at least

    3(3t−2)+(k−3t)=k+6t−6 > k+2t−7.

If t=1 and k≥4, an inside-triple anchor pair omits the triple
with no further merges, while a cross pair omits a pair and has one
merge. Both give m=k+2, with slacks 2k−3 and 2k−2, respectively,
so both are strong. A triple source uses one inside and one
outside partner (the blocks meet only at that source), and every
outside source uses two triple partners. These give three mixed
witnesses per eligible source. For fixed inside anchors the
extra count is 3(k−2)>2k−3 because k≥4.

### The disjoint-triple case k=3

The sole triple comprises all sources. The raw pair fiber is
supported entirely on the isolates. If the stars are unary this
follows from the complete omitted block; otherwise use a multileaf
anchor and the checked raw-support bound for a multileaf pair.
The lower bound is 13 and the nominal cap H(5)=16. The refined
singleton threshold is 12, hence all five rank-four isolate sets
are actual members, along with the full five-set. No ambient
singleton or pair can occur in a weak counterexample: slice by
outside trace of such a small member A; every nonempty slice has
its full A trace by union with A. Its total of 2|T|−|A| is
nonnegative, and the empty-outside slice has no empty trace, so
its total is positive. This contradicts the weak frequency bound.
Thus the raw pair fiber has at least seven of the ten isolate
triples (at least 13 members, of which at most six have rank≥4).

Partition the full ambient family by exact trace outside the five
isolates. In a nonempty slice let z∈{0,1} indicate the empty trace
and let l,e,b,c count ranks 1,2,3,4. Every nonempty slice contains
the full isolate trace, by union with the actual isolated five-set.
Its sum of 2|T|−5 is

    5−5z−3l−e+b+3c.

The pair-triple incidence graph on the five isolates is 3-regular
on both sides. Thus the e pairs in the slice have ≥e triple
supersets; at most three of these are not actual isolated triples.
Any supersets among the actual isolated triples are in the slice
by union, hence b≥e−3.

If z=1, all five rank-four sets are in that slice by union with
the empty trace's physical member. The score is then ≥12−3l≥0
for l≤4; if l=5, all triples occur by unions of singleton traces
and b=10≥e, giving score ≥0 as well. If z=0 and there are no
ranks one or two, its score is positive. Otherwise consider the
intersection of all the slice's rank-one and rank-two traces.
If empty, each rank-four set contains some rank-one or rank-two
trace of the slice, so all five are present by union with those
actual rank-four isolated sets. Thus score ≥5+15−15−3>0.
If the intersection is nonempty, all such traces share a point
and hence l≤1, e≤4. Any one of these low traces lies in at least
three rank-four sets, so c≥3 and the score is at least
5−3−4+9>0. In particular the empty-outside slice has z=l=e=0
and strictly positive score. Summing over slices gives an isolate
with strictly above-half frequency, contradiction.

## Overlapping triples

Let D≥1 be the number of deficit-two sources. The dual simple
graph on triples has one edge for each of these points, joining
its two triples. It is simple by pair uniqueness and has maximum
degree three. The earlier no-good-pair theorem and four-link
rule imply two disjoint dual edges must be opposite edges of a
K4: four distinct exterior mate links fail four independent
identifications only if they form an alternating four-cycle,
which gives the four dual cross edges. This K4 is saturated.
An outside dual edge would be disjoint from every internal edge,
forcing a forbidden cross adjacency to the saturated component.
If no edges are disjoint, the edge set is a star or triangle:
for two adjacent edges ab,ac any edge not through a must be bc,
which would preclude every further a-edge except ab and ac.
The max degree three gives at most four triple vertices in the
nontrivial component. In all cases write t0≤4 for the number of
triples in the sole edge-containing component and t for the
isolated triple vertices (disjoint from it and each other).
Then S=2(t0+t).

If D≥2, two deficit-two anchors give m≤k. For meeting dual
edges, omit the common triple and merge their two distinct
exterior mate pairs, each from its other triple. They cannot
coincide by pair uniqueness; two distinct links contribute
two identifications even if they meet. For opposite edges in the
saturated K4, omit their ordinary pair and merge three times
along the four-cycle. In both cases the lower bound Q−S+k+11
versus H(k)=Q+k+1 gives S≥10, so t≥1. A cross pair consisting
of a deficit-two source and a source of an isolated triple gives
m=k (ordinary anchor and three disjoint mate identifications),
slack S−9≤2t−1<k−1. Its lower therefore exceeds the full
singleton threshold H(k)−(k−1), so all five raw singleton
omissions are available. Each of the D+3t participating sources
uses two different opposite-kind partners, giving five mixed
witnesses. Fixing cross anchors leaves 5(D+3t−2) extra, greater
than slack ≤2t−1.

If D=1 and t≥1, then t0=2. A cross pair from the sole
deficit-two source to an isolated triple has m=k, and slack
S−9=2t−5, immediately negative when t≤2. For t≥3 it is still
less than k−1 (k≥5+3t); hence each cross list gives all five
singletons. Anchors in distinct isolated triples give m=k+1,
slack k+2t−3<2k−1, hence a strong list. Each isolated-triple
source uses its cross pair to the sole deficit-two source and
a strong pair to another isolated triple. The blocks are
ordinary and intersect only at the source in question; the
full list intersects the strong one in at least three singleton
holes. A fixed cross pair thus gains at least 3(3t−1)>2t−5
extra witnesses.

If D=1 and t=0, exactly two triples meet at the sole
deficit-two source p. Their four other vertices are its mates.
Every additional source is exterior (regular). There are three
full-singleton anchor types:

| Anchors | Geometry | Nominal m | Slack |
|---|---|---:|---:|
| p and an exterior source | Ordinary block, two disjoint other mate pairs merge | k+1 | k−3 |
| Mates from opposite triples | Ordinary block, two links meeting at p merge | k+1 | k−3 |
| p and any mate | Omit their triple and merge the other triple's mate pair | k+1 | k−4 |

These use S=4 and the individual deficits. Each slack is less
than m−1, ensuring full support and all singleton omissions.
Every mate uses one inside block and one ordinary block to an
opposite mate, and p uses its two distinct triples. This gives
five mixed witnesses at each of the five nonregular sources.
With no exterior source k=5, a fixed (p,mate) pair gains 15
witnesses against slack 1. Otherwise an anchor pair consisting
of a mate and an exterior source has m=k+2 (ordinary block and
one link) and slack 2k<2k+1, so is strong. Each exterior source
uses the (exterior,p) block and one such strong block, giving
three mixed witnesses. For fixed (p,exterior) anchors, the
four mates and k−6 other exterior sources give
20+3(k−6)>k−3 extra witnesses.

All triple cases are therefore impossible under the stated
previous inputs. The list lifts use the checked rank-two
atom bound, path quotient, and `raw_pairMax_sdiff_mem_of_isolate_atom_omission`.
The [supporting Lean checks](README.md) verify the finite strong list table, the weak-list pigeonhole step and the arithmetic of the score; the written raw-lifting application, rank profile and full case assembly are not end-to-end Lean claims.
