# Six isolates: unary designs with arbitrary triple overlaps

**Written proof with a small exact integer verification, not an
end-to-end Lean claim.** A weak ground-minimal height-six
counterexample with six isolates, at least two unary forcing stars
and an omitted-star design consisting of pairs and triples is
impossible. The argument here covers k≥9 with a triple; it combines
with the separately published labeled census for k=4,...,8, the
written unary all-pair theorem, and the 12-element theorem for
k≤3 after adjoining the empty set. Larger blocks, nonunary stars,
and one forcing source are not covered.

Let k be the number of sources, t≥1 the number of triples,
Q=binom(k,2), and d_r the number of triples through r. Distinct
triples cannot share a pair. The degree deficit of a source is d_r,
and the block count is Q−2t. Every pair of distinct sources lies in
exactly one omitted block. We use the earlier actual-fiber witness,
linked-quotient and rank-two atom bounds.

## Choose a maximizing pair in a triple

Let v count the sources with positive d and let D be the maximum
d_p+d_q over pairs belonging to any triple. Take a maximizing pair
p,q in a triple. Every positive source is a member of 2d_r
different co-triple pairs. Summing the degree pair sums over all
3t such pairs therefore gives 2 sum_r d_r². Since sum_r d_r=3t,
Cauchy gives

    3t D ≥ 2 sum_r d_r² ≥ 18t²/v.

In particular v≥ceil(6t/D), 6t≤kD, and D≥2. For any one source
the mates of different incident triples are disjoint, so
D≤2 floor((k−1)/2)≤k−1.

Write H(x)=1+x+binom(x,2), and let W be the number of blocks
avoiding both p and q. The fiber avoiding their chosen leaves has
baseline lower bound L, where

    W = Q−2t−2k+3+D,
    L = 3k+5+W = Q−2t+k+8+D.

Here the ground size is 2k+6, both anchors have block degrees
k−1−d_p and k−1−d_q, and their unique common block is counted
once in incidence inclusion–exclusion.

### Quotient from two matchings

Remove the common anchor triple. Every other triple through
p supplies a link between its two mates, both exterior to the
removed block by pair uniqueness. These links are a matching
because no two p-triples can share a second point. The q-triples
give another matching, and the matchings have no repeated edge:
a repeated mate pair would belong to two different triples. There
are D−2 total edges. The union of two matchings with no repeated
edge has degree at most two; its components are paths, alternating
even cycles of length at least four, or single points. Along an
edge the exterior sources have equal occurrence signature in the
compressed fiber, so one retains a single source per connected
component. Every path edge contributes an independent
identification, and exactly one is redundant per cycle. Thus there
are at least ceil(3(D−2)/4) independent identifications.
Keeping the six isolates gives nominal quotient dimension at most

    m = k+3−ceil(3(D−2)/4).

The actual output fiber has cardinality at most H(m). This is
a count of linked components rather than a supposition that
actual equalities are independent around cycles.

## Exterior two-star witnesses

For a block avoiding both anchors, choose any two of its sources
as its own anchors. This specifies its unique raw pair maximum;
different choices for a triple give the same raw maximum. Its
quotient uses the same kind of source-only links as above.
Let x bound the nominal dimension and let l be a lower bound on
that separate fiber. For a true-support complement with a atoms,

    l ≤ 1 + x + binom(a,2).

Take a₀ minimal in [0,x] satisfying this inequality. The
number of isolate-only atoms is at least
A(x,l)=max(0,6−x+a₀): choose one point per disjoint atom,
preferring a retained source point, and at most x−6 such
representatives can be source points. This proof also justifies
padding to a larger x: the true support size is still ≤x and the
number of source representatives is still ≤x−6, irrespective of
which isolates are absent. If a₀ does not exist and that block is
present, its fiber is already impossible; if that type of block
is absent no extra count for it is needed.

Each isolate-only atom yields a proper raw member by deleting the
nonempty atom from the raw maximum. The quotient identifies only
source representatives, so these relative isolate-only deletions
lift exactly, with no change to the omitted-star block. The
resulting member contains the fixed anchor leaves, since the
exterior block omits neither. Each deletion is different from
the unique raw maximum for its block, and other blocks have
different omitted leaves. No two different indexed deletions
can coincide. Each lacks at least two different terminal leaves,
so cannot be the ground or a one-point avoiding maximum: any
missing terminal leaf in that maximum must equal the one
avoided point. It is not an all-leaves canonical source witness.
Thus these are genuinely new members in the both-containing
count. Inclusion–exclusion on the original family transfers the
full additive count to the both-avoiding fiber because its
cardinality minus the containing cardinality is family size minus
the sum of the two anchor leaf frequencies, which is nonnegative.

For any exterior block, two anchors give nominal size at most k+4
and baseline at least Q−2t+k+8. So it supplies at least

    P = A(k+4, Q−2t+k+8)

new members. An exterior ordinary pair whose two sources have
positive degrees improves this. Each can choose an incident
triple not containing the other, providing two different mate
links. Both are exterior to that pair, and if the edges coincided
the two triples would share a pair. Two distinct edges give two
independent identifications even if they meet. Its nominal
dimension is at most k+2 and its baseline at least Q−2t+k+10.
It therefore supplies at least

    R = A(k+2, Q−2t+k+10).

Among the v−2 positive sources outside p,q there are
binom(v−2,2) candidate pairs. Exactly 3t−(2D−1) co-triple pairs
are exterior: p is in 2d_p co-triple pairs and q is in 2d_q,
with precisely the pair {p,q} counted twice. Every other
candidate pair is an actual ordinary exterior block. Thus the
number of improved blocks is at least

    G = max(0, binom(max(3,ceil(6t/D))−2,2) − 3t + 2D − 1).

Both W and G are lower-bound counting parameters for actual
blocks (W is exact). At each improved block we may use both
bounds and thus at least max(P,R) members. The necessary
inequality comparing the actual lower count to the cap is

    L + W P + G max(0,R−P) ≤ H(m).                       (1)

## All large parameters contradict (1)

If D≥11, use 6t≤kD and the polynomial H(x)=(x²+x+2)/2.
The baseline slack is at most

    H(k+3−3(D−2)/4) − (Q+k+8+D−kD/3).

This is a convex quadratic in D. On the interval [11,k−1] at
D=11 it is −k/12−411/32; at D=k−1 it is
−(13k²+38k−999)/96. Both are negative (k≥12 in this range),
so even the baseline exceeds the cap. The polynomial upper
also safely removes the ceiling, since H is increasing
throughout this nonnegative dimension range.

Now suppose D≤10 and k≥54. If t<k, the baseline for every exterior
block exceeds 1+(k+4)+binom(k−2,2) by at least 2(k−t)>0.
Thus P≥1. At the chosen anchors L≥Q−k+12, and the cap is ≤
H(k+3)=Q+4k+7. Consequently L+W exceeds the cap by at least
Q−9k+12>0.

If instead t≥k, then D≥6, v≥3k/5, and t≤5k/3. For an improved
exterior block its baseline exceeds 1+(k+2)+binom(k−4,2) by
at least 4k−2t−3>0, so R≥1. The anchor dimension satisfies
m≤k, and its slack is at most (10/3)k−13. Ignoring the positive
2D−1 term in G, there are at least

    binom(3k/5−2,2) − 5k

improved blocks (using the increasing polynomial for this
bound). They supply at least one new member apiece, irrespective
of P. Their excess over the slack is at least
9k²/50−59k/6+16, positive and increasing for k≥54.

## Finite integer remainder

Only 9≤k≤53 and 2≤D≤10 remain, with t≥1 and 6t≤kD. It is
enough to check (1) fails on every such tuple (even unrealizable
ones). An integer replay needs only the formulas above, testing
D up to min(10,2 floor((k−1)/2)). For each padded atom lower
bound, use the first a₀ in [0,x] passing its cap inequality; if
none passes, returning zero is conservative for this numeric
test, because a real block of that type then already fails
its cap. The companion replay checks strict positive difference
between the left side of (1) and H(m).

This argument uses the checked actual source-and-block baseline,
raw pair-hole noncanonical injection, terminal transfer, and
linked path quotient and raw isolate-only deletion lifts. The
graph reduction, padded atom count, and symbolic bounds are written mathematics. The finite arithmetic rows have [separate axiom-free Lean certificates](SixOverlapFinite.lean); this is not an end-to-end Lean proof of the exclusion.
