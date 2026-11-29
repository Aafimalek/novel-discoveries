# Exactly six isolates: the larger-block remainder

**Independently audited written proof, with a finite integer remainder.
Not an end-to-end Lean claim.** A weak ground-minimal height-six
counterexample with exactly six isolates, at least two unary sources,
and a block of size at least four cannot have k≥9 sources and maximum
source deficit at most five. Combined with the previous small-design,
maximum-deficit, nonunary and pair/triple exclusions, this eliminates
exactly six isolates in the multiple-source case. Zero sources is the
six-point case of the earlier small-ground theorem. The one-source
case and unrestricted height six are not settled here.

## Block data and overall witness inequality

Let k count sources, Q=binom(k,2), N count blocks, and S=Q−N.
The degree deficit d_i of a source is k−1 minus its number of
incident blocks. Its value is the sum of the excesses |B|−2
of its incident blocks. Let d=max_i d_i and let v count sources
with positive deficit. Since there is a block of size at least
four, d≥2, S≥5, and v≥4. By hypothesis d≤5.

A block of excess e=|B|−2 contributes e(e+3)/2 to S and has
e+2 vertices. Its contribution is at most 2(e+2)e/3, whence

    3 S ≤ 2 sum_i d_i ≤ 2 v d ≤ 2 k d.

Let U=Q−S+k+8, and H(m)=1+m+binom(m,2). The actual raw
pair-avoiding fiber at fixed anchors p,q has baseline at least
U+d_p+d_q, and if its nominal quotient contains at most m
coordinates then its cap is H(m). More precisely, the baseline
count equals 3k+5 plus the exact number of blocks avoiding
both anchors; this uses n=2k+6 for unary stars and the usual
actual family count from ground, one-point maxima, source
witnesses and exterior block maxima.

If an exterior block has a nominal size at most x and its own
fiber has baseline at least l, define

    A(x,l) = max(0,6−x+a),

where a is the minimum nonnegative integer ≤x for which
l≤1+x+binom(a,2). If there is no such integer, that block
already contradicts its own cap. Otherwise its rank-two
complement has at least a atoms. Choose one point per disjoint
atom, preferring a source coordinate. There are at most x−6
source coordinates even at a padded nominal cap, so there
are at least A(x,l) isolate-only atoms. Choosing each as a
relative omission and restoring source links gives proper
actual submembers of the block maximum deleting those exact
isolates from the raw maximum. They preserve its omitted
block. The padding is justified both in the atom cap
(1+x+binom(a,2)) and in the upper bound x−6 on the possible
source representatives, independently of the actual support.

Every block gives P=A(k+4,U) such members. An ordinary pair
whose two sources have positive deficit gives
R=A(k+2,U+2): some nonpair block through each anchor has a mate
group of size at least two, entirely exterior to the ordinary
pair. The groups meet in at most one point by pair uniqueness.
Hence they contribute at least two independent identifications,
and their positive deficits add at least two to the baseline.

For each fixed anchor pair, all the extra members counted from
exterior blocks contain both fixed leaves. They are proper
below the maximum of their own block, so distinct from all
canonical pair maxima (the omitted block is unchanged). They
are distinct from each other by block and deleted subset, from
the all-leaves source witnesses by their missing leaves, and
from the ground and one-point avoiding maxima by having two
distinct missing terminal leaves. These are the checked raw
hole distinctness hypotheses. The weak frequency inequalities
transfer this entire disjoint count to the both-avoiding fiber.
Consequently, if its baseline is at least L and there are at
least G ordinary positive-deficit exterior pairs, we obtain

    L + W P + G max(0,R−P) ≤ H(m),                 (1)
    W = max(0,L−3k−5).

Here W is a lower bound on the total number of exterior blocks,
and G is a lower bound on a subclass of those blocks.
For the inequality, every exterior block supplies P and each
improved one supplies max(P,R), so no presumed disjointness
between its own two ways to lower-bound its hole count is needed.

## Rank split at a minimum-degree source

Fix a maximum-deficit source p. The blocks through p with p
removed partition the other sources into its p-groups, including
singleton groups. The total group excess (size minus one) is d.
For an anchor q distinct from p, omit the block through p,q
and retain one coordinate for each remaining p-group. This,
together with the six isolates, gives initial nominal dimension
k+4−d. Each off-p block through q identifies the p-group labels
of all its other vertices: they are exterior to the anchor
block and lie in different groups since otherwise two blocks
share a pair. Its label identifications have rank at most its
excess |B|−2. Use the maximum additional rank over q, with
values ≥2 grouped together as r=2. These rank bounds follow
by retaining one representative in each linked component;
nominal classes need not have different actual signatures.

* **r=0.** No off-p block is nonpair. The p-block excesses sum
  to d and by convexity their total loss satisfies S≤d(d+3)/2.
  Choose q in a nontrivial p-group, so d_q≥1. Take
  L=U+d+1 and m=k+4−d.
* **r=2.** Choose q realizing at least two independent
  identifications. Their rank is bounded from above by the sum
  of the excesses of the incident off-p blocks, which is at
  most d_q. Thus d_q≥2. Take L=U+d+2 and m=k+2−d.
* **r=1.** All off-p nonpairs are triples (a larger block
  would already merge at least two pairs of labels). Some
  off-p triple exists. Choose q in one, so d_q≥1. Take
  L=U+d+1 and m=k+3−d.

In all cases both selected anchors have positive deficit.
The v−2 exterior positive-deficit sources
have binom(v−2,2) distinct candidate pairs. The total number
of co-nonpair pairs in the design is at most floor(3S/2):
a nonpair block costs s≥2 and uses s+1≤3s/2 such pairs;
different blocks do not repeat pairs. Thus for r=0,2 use

    v₀=max(4,ceil(3S/(2d))),
    G=max(0,binom(v₀−2,2)−floor(3S/2)).

Any candidate pair left after deleting the co-nonpair pairs
is an actual exterior ordinary block of the improved type.

## Sharper counting in the one-merge case

For r=1 the off-p triples run over three-group label classes.
At a participating source, two triples with different
unordered other-label pairs would give two independent
identifications at that source's anchor with p. Therefore
different classes have disjoint participating sources.
For a class with sorted positive participation counts a≤b≤c,
at most ab triples occur. The excess of three times this
triple count over a+b+c is at most 3ab−a−b−c. If the budget
of the class is e=a+b+c−3, the maxima for e=0,...,5 are
0,−1,1,6,5,10 (by listing positive ordered triples).
Over all classes the budgets sum to at most d: a p-group of
size s visited by j≥1 classes has at most s distinct used
sources, hence contributes at most s−j≤s−1. The maximum summed
excesses for d=2,3,4,5 are therefore B_d=1,6,6,10. If t is
the number of off-p triples, then

    3t ≤ k−1+B_d,
    v ≥ 3t−B_d+1,

where the second bound also counts the positive-deficit source p.

Let e_1,...,e_u be the positive p-group excesses. They sum to d,
and some e_i≥2 because the larger block cannot be off p. The
exact loss is S=sum_i e_i(e_i+3)/2+2t. If there is only one
nontrivial group (u=1), each off-p class uses at least two
singleton groups. Such a class contains at most one actual
triple, since its two singleton vertices have a unique block.
Also a singleton participates in at most one class. There
are k−d−2 singleton groups in this case, so 2t≤k−d−2.

The exact total of co-nonpair pairs is S+u+t (each nonpair
contributes its loss plus one). Exactly d+u such pairs are
incident with p, counting the points in its nontrivial groups.
At least two are incident with the selected q in an off-p
triple. The overlap of these two incident collections is
at most the single pair p,q. Hence at most S+t−d−1 co-nonpair
pairs survive exterior to the anchors. We can use

    v₀=max(4,ceil(3S/(2d)),3t−B_d+1),
    G=max(0,binom(v₀−2,2)−(S+t−d−1)).

## Symbolic exclusion k≥54

First suppose S<2k. The general exterior-block baseline
U exceeds 1+(k+4)+binom(k−2,2) by 2k−S>0, implying P≥1.
As S is integral and each anchor choice adds at least
d+1≥3, L≥Q−k+12. The slack cap H(m) is at most
H(k+3)=Q+4k+7. It follows that

    L+W−H(m) ≥ Q−9k+12 > 0

for k≥54. This contradicts (1).

If S≥2k, then d≥3 by 3S≤2kd. Also r≥1, since r=0 would
give S≤d(d+3)/2≤20. Thus m≤k and
L≥Q−(7/3)k+12 (and hence ≥Q−(7/3)k+11).
Using the conservative latter lower bound, slack is at most
(10/3)k−10. For an improved exterior ordinary block, the
baseline U+2 exceeds 1+(k+2)+binom(k−4,2) by
4k−S−3≥(2/3)k−3>0, since S≤10k/3. Therefore R≥1.
The support bounds give v≥3k/5 and total co-nonpair
pairs ≤floor(3S/2)≤5k. There are at least
binom(3k/5−2,2)−5k improved blocks (using the increasing
real polynomial at these arguments). Regardless of P, these
alone give at least that many proper deleted-block witnesses,
whose excess over available slack is at least

    9k²/50 − 59k/6 + 13.

This is positive at k=54 and increasing thereafter, again
impossible.

## Exact integer remainder, k=9,...,53

It remains to test (1) on numerical data satisfying the
preceding case constraints. The input ranges are:

- k=9,...,53 and d=2,...,5.
- r=0,2: S ranges from 5 through floor(2kd/3); for r=0
  also require S≤d(d+3)/2. Use the general v₀,G bounds.
- r=1: enumerate positive partitions of d with a part at
  least two. Let t range from 1 through floor((k−1+B_d)/3),
  using 2t≤k−d−2 when the partition has one part. Compute
  S from this partition and t and keep 3S≤2kd; use the
  sharpened v₀,G bounds.
- In each row evaluate A(x,l) by searching integer atom
  counts from 0 through x. If no count passes its cap,
  assigning zero is conservative for the numeric expression:
  any actual block of that type then already contradicts its
  own cap, and an absent type contributes no witnesses.

The three predicted row counts (r=0,1,2) are respectively
1,440, 6,983, 12,255 and each has recorded minimum excess
2 for the left side of (1) over its right side. Rows need
not arise from any actual block design; keeping impossible
numerical data only strengthens this finite check. The
rank split, label-class and symbolic steps above are written
deductions, distinct from the checked raw-hole, quotient and
counting tools.
