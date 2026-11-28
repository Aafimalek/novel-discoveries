# Static three-copy target with a connected weighted 5-core

This is a next exact construction to test, not a chromatic
lower bound. Unlike a disjoint repetition of an earlier
gadget, its three native blocks each have a connected unit
spine. Each block pair has five verified different geometric
unit joins. The connected component also escapes the
rotation-invariant mod-5 displacement screen. An optional
exact refinement defeats residue-constant five-coloring
but not necessarily ordinary five-coloring.

Use s=√−3, r=√33, j=√−7, K=Q(r,s), and the same native
2-adic embedding and valuation as the
[three-copy proofs](../hn-many-rotation-gluing/README.md).
Define

    ρ=(3+j)/4,                 σ=(5+rs/3)/6,
    T=ρ+ρ⁻¹=3/2,               S=ρ²+ρ⁻²=T²−2=1/4,
    q=σ−conj(σ)=rs/9,
    γ=(1+4q)/(1−4q)=(-167+8rs)/185.

These rotations have complex norm one. In the bitmask basis
with squares −3,33,−7, the radicands are independent by the
prime valuations at 3,7,11 and the sign. The adjacent and
extreme angles have offsets h=1 and h=2 respectively:
2(1−Re ρ)=1/2 and 2(1−Re ρ²)=7/4. These rotations are
exterior to K and satisfy the prior three-copy six-color
upper bound. No new lower bound follows from that.

## Five coupled exact rhombi

For u=0,1,2,3,4 include

    A_u=Sγ^u,       B_u=(S+1)γ^u,
    C_u=ρTγ^u,      D_u=ρ²γ^u.

The four intended unit directions follow from

    B_u−A_u=γ^u,            C_u−D_u=γ^u,
    A_u−D_u=γ^uρ⁻²,         B_u−C_u=γ^uρ⁻².

Thus each rhombus is A_u—B_u—C_u—D_u—A_u.
Its adjacent or extreme cross edges contribute one join
to each of the three unordered block pairs.

At 2, q is a unit and γ−1=4q(γ+1) has valuation three
(use γ−1=8q/(1−4q)). Hence γ^u≡1 mod 8O. All A_u and B_u
belong to the native coset S+O in copy 0 of valuation −2;
all C_u come from T+O in copy 1 of valuation −1; and all
D_u belong to the integral coset O in copy 2. At 5,
use the two split evaluations s↦±s₅ where s₅≡2r mod 5.
Then rs₅≡1 mod 5. The numerator of γ in the plus branch
is −167+8rs₅≡1 mod 5, so γ has valuation −1 there;
conjugation and norm one give valuation +1 in the other
branch. No nonzero power of γ is real (the two valuations
of a real element would be equal). The powers used above
are therefore distinct. A_u and B_v cannot coincide
because their real radii are different. Distinct copies
intersect only at the origin. Thus each pair of native
blocks has at least five distinct interblock unit edges,
not just edge multiplicity from repeated coordinates.

### Connect the native blocks, rather than grouping disconnected copies

For each of the three anchor chains based at a=S,T,1, and
each consecutive u,u+1, take the four successive unit
displacements

    γ^u σ,  −γ^u conj(σ),  γ^(u+1) σ,  −γ^(u+1) conj(σ).

Repeat this list exactly 4a times (respectively 1,6,4).
Its concatenated sum is aγ^u(γ−1), so the path goes
from aγ^u to aγ^(u+1). Apply the corresponding copy
rotation to the whole native path. The directions all
have norm one and are integral at the native 2-adic
place, so each path stays within the same native coset.
Include its intermediate vertices. In copy 0, each B_u
is already adjacent to A_u; hence every marked join
endpoint is in the connected native spine of its block.

This gives at most 20+4[(4−1)+(24−1)+(16−1)]=184 sites.
All three connected blocks meet both other blocks with
at least five edges each, so none is removable by the
weighted degree-at-most-four peeling rule, even when
one partitions into native connected components rather
than grouping disconnected pieces. Extra exact unit edges
can only increase these counts. The geometric component
containing the spines has direction 1 (u=0 native edge)
and a unit direction γρ⁻² of pole order one at 5:
the valuation of the coefficient vector of γ is −1 by
the split test, and multiplication by ρ powers preserves
coefficient valuation because those multipliers and
their inverses are coefficient-integral at 5.
Consequently the component's direction ratio fails the
[rotation-invariant mod-5 test](../hn-three-copy-pole-control/README.md).
This is not a separate dangling pole decoration.

## Optional deterministic refinement against a common residue palette

At each of S, ρT, ρ² add a translated native wheel plus
Moser-spindle union, the 11-point native shape from
the [128-site recipe](../hn-three-copy-stress/README.md),
appropriately rotated for its copy. At most 30 additional
sites are needed because the centers already occur.
The wheel at S gives all six pairs between its four
native residue labels as actual edges.

For each k=1,2 add four exact bridge pairs from copy 0
to copy k, using the
[quadratic parametrization](../hn-three-copy-stress/README.md).
At k=1 take (A,B)=(S+1,T), and at k=2 take (S,1).
For c_k=Re(ρ^k), put

    D=1−c_k²,    a₀=1/A,    t₀=B/A,    U₀=a₀+t₀−c_k.

For each ξ in {0,1,ω,1+ω}, ω=(1+s)/2, express
−ξ/A²=δ+b s with rational δ,b, and set

    U=U₀+δ,   V=(D−3b²)/U,   a=(U+V)/2,   t=c_k+(U−V)/2,
    X=1/(a+b s),   Y=t X.

Add X,ρ^kY. The norm identity N(a+b s)=t²−2c_k t+1
shows these are unit edges whenever denominators are
nonzero. Here v₂(A)=−2, v₂(a₀)=2, v₂(c_k)=−h_k−1
and v₂(t₀)=h_k. The two rational coefficients δ,b
have valuations at least three; hence U has valuation
−h_k−1. The exact real error is

    a−a₀−δ = −[δ(δ+2a₀)+3b²]/(2U),

which has valuation at least 6+h_k. Thus a+b s agrees
to that precision with (A−ξ)/A², has valuation two, and
its reciprocal X agrees with A+ξ modulo 2O. For the
last claim the reciprocal of (A−ξ)/A² differs from A+ξ
by ξ²/(A−ξ), of valuation at least two. Hence the four
X sites cover the four residues of S+O for each k.
The [upper-neighbor estimate](../hn-rational-rotation-gluing/README.md)
shows the new Y sites lie in the native 2O cell of the
corresponding old target B. At ξ=0 all four total
endpoints are already present, so this refinement adds
at most 12 sites.

In any coloring constant on the four named lower
residue cells and on the two named target cells, the
wheel forces the lower cells to use four different
colors. The two target cells have different colors
because C₀ and D₀ are adjacent, and every lower cell
has a bridge to both. Thus it defeats such a restricted
five-coloring. This is not a proof about ordinary
five-colorings; the earlier 128-site fixture defeated
the same restriction and split the cells in a verified
ordinary five-coloring. 

## Bounded first test, not run

The entire recipe (including both optional additions)
has at most 226 sites, thus at most 25,425 unordered
pairs. Generate exact rational coefficient tuples in
the multiquadratic basis with squares (−3,33,−7);
deduplicate and verify the full norm graph in both
generic product and real/imaginary formulas used in
the [earlier checker](../hn-three-copy-stress/README.md).

In order:
1. Confirm the intended spines and the 15 distinct
   joins remain, the coil is one unit-connected component,
   and the graph still escapes the rotation-invariant
   displacement screen. All are predicted by the exact
   displayed construction.
2. Record weighted block degrees and the interblock
   residue-incidence table, splitting any auxiliary
   patch vertices that are not natively connected
   from the main spines. Apply ordinary vertex peeling
   and any stronger block-color permutation/matching
   filters before a coloring search. A partial failure
   of a restricted filter is not non-five-colorability.
3. A later *authorized* single ordinary-five positive
   model test must verify every actual induced unit edge
   directly. If a positive witness is obtained, report
   which constraints it bypasses; no UNSAT claim without
   an independently replayed complete certificate.

The optional refinement in this plan remains untested. The
[spine-only replay](README.md)
verified 184 sites with the intended weighted block 5-core,
but found that skeleton is bipartite. No Lean, solver,
or Git was used.
