# Six isolates: unary designs with disjoint triples

**Independently audited written proof; not an end-to-end Lean result.**
A weak ground-minimal height-six counterexample with exactly six
isolates and unary forcing stars cannot have an omitted-block pair
design consisting of pairs and at least one triple, with all triples
pairwise disjoint. Overlapping triples, larger omitted blocks,
nonunary stars and the one-source case are outside this theorem.
No finite design enumeration is needed for this proof.

Let k count sources, t count triples, Q=binom(k,2), and write
H(m)=1+m+binom(m,2). Disjointness gives 3t≤k. The true ground
has size 2k+6 by unary stars. Write d_p for the degree
deficit of p; this is one on a triple and zero otherwise.
The total omitted-block count is N=Q−2t.

## Actual witnesses and transfer

For fixed anchors p,q, the standard lower bound for the fiber
avoiding both of their chosen leaves is 3k+5+W, where W counts
omitted blocks avoiding both anchors. Indeed the baseline is
(ground size) + (number of sources) + W − 1. Blocks through two
distinct sources have a unique common block, so

    W = N+1−(k−1−d_p)−(k−1−d_q)
      = Q−2t−2k+3+d_p+d_q.

The actual compressed fiber retains the centers not in its anchor
block plus the isolates, then identifies linked exterior center
coordinates. The raw maximum is present at every retained source
representative; some isolate coordinates may be absent. The
compression preserves size, union closure and height at most three.
Its nominal dimension m gives cap H(m). Complement on the true
support of size u≤m to get rank at most two in the nonempty
intersection-closed family containing the empty member.
With a disjoint nonempty minimal closed members (atoms), the
refined bound is 1+u+binom(a,2)≤1+m+binom(a,2).
Thus a residual slack strictly below

    binom(m,2)−binom(m−d,2)

forces at least m−d+1 atoms. Here residual slack is the upper cap
minus the current witness lower bound. Negative slack is already
a contradiction.

Choose one representative in each disjoint atom, using a source
coordinate whenever possible. At most m−6 representatives can
be source coordinates, so the number i of isolate-only atoms is
at least max(0,6−m+a). Each such atom is an actual relative
isolate omission: from the compressed maximum, delete that
atom. It lifts through the linked source quotient and the usual
star compression to an actual proper member obtained by deleting
exactly those isolates from the raw maximum. This uses only
linked source-coordinate twins, not any identification involving
an isolate. In particular it preserves precisely the same omitted
block, even when the raw maximum already missed other isolates.

For fixed p,q count these deletions from every exterior block.
For a triple block take any two of its sources as anchors: the
actual raw maximum is the unique maximum for the same omitted
block, so choose one such anchor pair per exterior block when
counting its holes. These members are distinct across blocks
by their omitted leaves, and distinct within a block by the
proper deleted atom. They contain both fixed anchor leaves
since their omitted block avoids p,q. They are not canonical
source witness tops, which contain all leaves, nor any pair
maximum: the only pair maximum with their block label strictly
contains them. They omit two distinct terminal leaves of the
block, so are neither the ground nor any single-coordinate
avoidance maximum (if such a maximum omits a terminal leaf,
that leaf must equal its avoiding coordinate). Thus every one
is an additional witness to the both-containing count.

For each exterior source r, take any two distinct incident
blocks. Distinct such blocks meet exactly at r. Suppose they
have i and j isolate-only atoms. Choosing representatives of
their disjoint atoms in the six isolates gives at least
max(0,i+j−6) common representatives. Different common
representatives identify different atom pairs (each atom got
one representative), and those nonempty intersections are
pairwise disjoint and hence distinct. If the two maxima
immediately miss respective isolate sets M,N, the absolute
holes are M∪A and N∪B. The intersections of these holes still
distinguish the chosen atom pairs: restricted to the isolates
outside M∪N, they equal A∩B, since each intersecting point
belongs to both true supports.

In unary stars the complement of a raw member of this type is
the union of the whole stars of its omitted block with its
absolute isolate hole. Unioning the two lifted members has
complement the intersection of their complements, which is the
star of r and the intersected isolate hole. Thus each distinct
nonempty intersection gives an actual mixed one-star witness.
Its partner blocks may contain the fixed anchors: neither
anchor is r, and only the star of r is absent from the resulting
union. These witnesses are disjoint from the two-star-or-more
witnesses and the baseline by the established mixed-witness
distinctness (one omitted star and a nonempty isolate hole).
Different (r, hole) pairs give different sets.

One can count both new classes simultaneously: the number of
family members containing both anchor leaves is no larger than
the number containing neither, since the difference between
the latter and the former is family size minus the two leaf
frequencies. In particular the lower bound is supplemented by
the sum of the two distinct extra counts, not by their maximum.
These deductions use the checked combined count and its exact
raw hole conditions; they do not require the raw maxima to
contain all isolates.

## Nominal dimensions and large k

The quotient deletes the whole anchor block. If a triple
contains exactly one anchor, its other two elements are a
linked mate pair and give one identification. All such
identifications are independent for disjoint triples. Hence:

| Anchor type | m | Initial slack |
|---|---:|---:|
| Same triple | k+3 | 3k+2t−3 |
| Different triples | k+2 | 2k+2t−6 |
| Triple and regular source | k+3 | 3k+2t−2 |
| Two regular sources | k+4 | 4k+2t+3 |

A regular source means a source in no triple. Here the lower
bound equals Q−2t+k+8+d_p+d_q, and the table subtracts it
from H(m). With 3t≤k the first three slacks are below
4m−10=binom(m,2)−binom(m−4,2), and the last is below
5m−15. Thus each such anchor type has at least m−3 atoms
(first three) or m−4 atoms (last); every block has at least
two isolate-only atoms. If a listed type is actually absent,
no bound for it is needed.

Fix anchors inside a triple. The exterior-block count is

    W = binom(k−2,2) − 2(t−1),

because each of the t−1 exterior triples replaces three pairs
by one block. The 2W proper deletions alone exceed the slack
by k²−8k+13−6t. This is ≥1 for k=8 (where t≤2), and at least
k²−10k+13>0 for k≥9 (where 3t≤k). Thus k≥8 is impossible.

## Intermediate orders: derivation of the finite table

For each relevant anchor type, compute the minimal a with
binom(a,2)≥binom(m,2)−initial slack, then subtract m−6 to
obtain a lower bound on the isolate-only atoms. For k=5,6,7
the possible t and the resulting bounds are:

| k | t | Same triple | Different triples | Triple/regular | Two regular |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 4 | — | 4 | 3 |
| 6 | 1 | 4 | — | 4 | 3 |
| 6 | 2 | 4 | 5 | — | — |
| 7 | 1 | 4 | — | 4 | 3 |
| 7 | 2 | 4 | 5 | 4 | — |

Use fixed anchors within one triple throughout. At t=1 the
exterior sources are the remaining mate and k−3 regular
sources. The two-star count is
4(k−3)+3 binom(k−3,2). For the mate, choose its own triple
and its cross block with a regular source; for a regular
source choose cross blocks to two triple sources. These
partner counts are 4+4, thus give 2(k−2) one-star witnesses.

At t=2 the exterior triple contributes four deletions; pairs
joining the remaining mate to its three points contribute
5·3. For k=7 the one regular source has four cross pairs
outside the anchors (to the mate and the three exterior-triple
sources), contributing 4·4 more. Each of the four exterior
triple sources chooses two partners in the other triple,
giving 5+5−6=4 witnesses. The regular source, if present,
chooses two triple partners via cross blocks, giving two more.
The resulting counts are:

| k | t | Initial slack | Proper block deletions | One-star unions |
|---:|---:|---:|---:|---:|
| 5 | 1 | 14 | 11 | 6 |
| 6 | 1 | 17 | 21 | 8 |
| 6 | 2 | 19 | 19 | 16 |
| 7 | 1 | 20 | 34 | 10 |
| 7 | 2 | 22 | 35 | 18 |

Each combined count exceeds its slack.

## Boundary orders

At k=4 there is a unique triple plus a regular source. Both
inside and cross anchors have m=7, with slacks 11 and 12.
Initially each type gives at least four isolate-only atoms.
Inside anchors receive four proper deletions from the sole
exterior pair (the triple mate and regular source), and two
mixed witnesses per remaining source. Thus residual slack
is at most 3. Cross anchors receive two mixed witnesses
from each of the two remaining triple sources: such a source
uses its own triple and its cross block with the regular
anchor, whether or not these partner blocks contain the
fixed anchors. Thus residual slack is at most 8. Losing
one atom costs 6; losing two costs 11. Accordingly the inside
block supplies six pure atoms, and each cross block at least five.
Fix inside anchors again. The exterior pair gives five
deletions. The remaining mate chooses the inside block and a
cross block, giving 6+5−6=5 mixed witnesses. The regular
source chooses two cross blocks, giving 5+5−6=4. In total
14 exceeds the initial slack of 11.

At k=3 the unary ground has size 2·3+6=12. Adjoining the
empty set and applying the Vučković–Živković 12-element theorem
gives a point in at least half the enlarged family, hence
strictly more than half of the original family.

The transitive linked quotient and `top_sdiff_mem_of_trace`
supply the representative restoration, and
`raw_pairMax_sdiff_mem_of_isolate_atom_omission` supplies the
actual isolate-only lift; the earlier two-star and combined
witness modules establish the relevant distinctness and transfer.
The six-isolate thresholds, table and case assembly here are
written, not yet kernel-checked.
