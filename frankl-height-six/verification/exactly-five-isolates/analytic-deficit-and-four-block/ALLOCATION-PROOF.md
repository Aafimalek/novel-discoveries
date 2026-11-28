# An analytic proof of the five-isolate maximum-deficit bound

**Written proof, independently audited; not checked in Lean.**
For a weak ground-minimal counterexample at height at most six with
exactly five isolates and at least two forcing sources, the
omitted-star pair design has maximum degree deficit at most two.
This is an alternative to the earlier exact partition/order replay
in the [earlier note](../theorem-note.md), not a stronger deficit bound.
It needs no enumeration of designs or source counts. The only small
table is the allocation of at most five units into integer triples.

Let k count sources, Q=binom(k,2), N count blocks, and S=Q−N.
Write g_v for the number of blocks incident to v and d_v=k−1−g_v.
Fix a minimum-degree source p with g=g_p, so d=d_p=k−1−g.
The blocks through p with p removed give g nonempty groups of the
other k−1 sources, including singleton groups. Their excesses
|group|−1 sum to d. Also g≥1, hence k≥d+2. Put H(m)=1+m+binom(m,2).

## Prior anchor inputs and reduction

Use the already established pair-design, witness, and signature inputs:
1. The degree defect at v is the sum of |B|−2 over its blocks.
2. For distinct anchors p,q the pair-avoiding fiber contains at least
   N+k+7+d+d_q members. Indeed the ground has size at least 2k+5,
   there are N−g_p−g_q+1 blocks avoiding both anchors, and the
   established witness count gives the stated lower bound.
3. In the p,q fiber delete the entire block through p,q. The remaining
   sources fall into the other g−1 p-groups of equal occurrence
   signature. Keeping the five actual isolate coordinates gives upper
   bound H(g+4). Any r independent additional identifications among
   those nominal groups lower this bound to H(g+4−r).
4. The standard incidence Cauchy bound is
   N ≥ k g²/(k−1+g).

All these inputs work without unary stars (nominal coordinates count
groups, not physical points). To recall why the added identifications
apply: take an off-p block through q. Each other vertex is outside the
anchor block and lies in a different p-group, because sharing two
vertices with a block through p would violate pair uniqueness. The
anchor q is omitted, so the link signatures of those vertices are
equal throughout the pair fiber. This identifies |block|−2 distinct
p-groups. Two different unordered two-group links are independent:
they merge two disjoint pairs or form a path on three labels.

Dropping d_q, the starting bounds and Cauchy imply

    (d−12)g² + (d−12)g + d(4d−6) ≤ 0.

For d≥12 this is impossible. Separately, each block with excess
e=|B|−2 contributes (e²+3e)/2 to S, and this is at most
(2/3)|B|e. Summing gives S≤2kd/3. Thus the unmerged slack between
H(g+4) and the lower bound without d_q is at most

    Δ=(3−d/3)k+(d²−9d)/2.

One merger costs g+4=k+3−d. For 6≤d≤11, the difference
Δ−(g+4) is nonincreasing in k, and at k=d+2 equals
(d²−13d+6)/6<0. No extra merger is then possible, so every
nonpair block is through p. For 3≤d≤5, two independent
mergers cost 2(g+4)−1>Δ: the difference equals
(1−d/3)k+(d²−5d−10)/2<0. Thus only one extra merger is
possible and every off-p nonpair block is a triple.

If every nonpair block is through p, the sum of their excesses is
d and convexity gives S≤d(d+3)/2. Substituting this directly
into the unmerged upper minus lower gives slack at most
(d−3)(d−k)−d_q. Take q from a nontrivial p-group: d_q≥1.
The slack is negative for d≥3. Consequently d≥6 is excluded,
and for each remaining d=3,4,5 an off-p triple exists.

## New allocation bound

An off-p triple meets three different p-group labels. For each
source q in such a triple its other two group labels are identified
in the p,q encoding. Two different unordered label pairs among
q's triples would give two independent identifications, forbidden.
Therefore each participating source belongs to exactly one
*class* of triples, where a class is defined by its three group
labels. This is a claim about actual participating vertices, not
just a choice of representative from a group. Different classes
have disjoint participating vertex sets even when they use some
of the same group labels.

For one class, write 1≤a≤b≤c for the numbers of participating
vertices in its three groups and e=a+b+c−3. There are at most
ab triples in the class, since each uses a different pair from
the two smaller groups. Its excess incidence
(three times its triple count minus its participating vertex count)
is at most 3ab−a−b−c. In an original p-group of size s, if r
different classes use it, their disjoint used vertices total at
most s. Its contribution to the sum of class budgets e is therefore
at most s−r ≤ s−1 if r≥1, and zero otherwise. Summing gives total
budget at most d.

The small table lists the maximum of 3ab−a−b−c over positive
ordered triples with sum e+3:

| e | Maximizing (a,b,c) | Maximum |
| --- | --- | ---: |
| 0 | (1,1,1) | 0 |
| 1 | (1,1,2) | −1 |
| 2 | (1,2,2) | 1 |
| 3 | (2,2,2) | 6 |
| 4 | (2,2,3) | 5 |
| 5 | (2,3,3) | 10 |

For total budget ≤3, ≤4, and ≤5 the maximum summed entries are
6,6,10 respectively: use one entry of size 3, 3, or 5; if two
nonzero positive entries are used with budget ≤5, the best
possibility is 3+2 yielding 7, or 2+2 yielding 2. An entry
of size one is nonpositive and size zero contributes zero.
Since the classes together use at most k−1 sources, the number
t of off-p triples obeys

    3t ≤ k+5  for d=3,4;     3t ≤ k+9  for d=5.

## Contradiction including the small orders

Take q in an off-p triple, so one merger and d_q≥1 apply.
The lower versus the merged upper H(k+2−d) implies

    S ≥ Q+k+8+d−H(k+2−d).

For d=3,4,5 respectively the required losses are k+10, 2k+10,
and 3k+9. On the other hand S=S_p+2t, where the lost blocks from
p-blocks contribute S_p≤d(d+3)/2. Combined with the class bounds,
the resulting upper losses are:

| d | Upper loss | Strict contradiction |
| --- | --- | --- |
| 3 | 9+2(k+5)/3 | k≥8 |
| 4 | 14+2(k+5)/3 | all k≥6 |
| 5 | 20+2(k+9)/3 | k≥8 |

At d=5,k=7 and d=3,k=5 there is only one p-group, so an off-p
triple is impossible. At d=3,k=6 the integral bound t≤3 gives
S≤15 against S≥16. At d=3,k=7, reaching S≥17 would require
S_p=9 and t=4. Equality in the square bound for S_p means
exactly one positive group excess, of size three. There are then
exactly three p-groups, of sizes 4,1,1. Every off-p triple contains
both singleton vertices, and pair uniqueness allows at most one
such triple. This finishes all cases d≥3.

This proof does not address deficits zero, one or two. Its input map
is the checked pair design `starBlocks_pairDesign`, link signatures
`compressed_pair_signatures_eq_of_blockLink`, signature Sauer bound
`pair_fiber_card_le_sauer_block_signatures`, additive witness count
`leaf_pair_count_with_blocks`, and the previously checked incidence
Cauchy argument within `FranklAtLeastThreeIsolates`. The full argument is written. [Supporting Lean checks](README.md) cover the allocation table, the list-bound arithmetic, and the final numeric reduction, not the combinatorial bridging steps.
