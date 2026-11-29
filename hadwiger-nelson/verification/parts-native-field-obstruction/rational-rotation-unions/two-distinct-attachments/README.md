# Exact two-attachment control with induced pentagons

This is a finite negative control beyond the
[single-center patch coupling](../four-patch-center-control/README.md).
The 114-site graph is **exactly four-chromatic** even though
two distinct sites participate in its copy joins. It gives
neither a six-chromatic graph nor a new plane bound.

## Exact coordinates

Put s=√−3, r=√33, j=√−24599 and K=Q(r,s). Use

    x₊=1/2+rs/12,       x₋=x₊−1,
    t=26/19,           λ=(13+8s)/19,
    ρ=(9779+71j)/14820,
    y₊=tx₊,            y₋=tx₋.

The square classes −3,33,−24599 are independent: 24599
has odd 17-adic valuation (24599=17·1447), then 33 has odd
11-adic valuation, and −3 is nonsquare. The exact
coordinate basis uses the corresponding eight bitmask
monomials. We have N(x₊)=N(x₋)=15/16, N(λ)=N(ρ)=1,
and λ+conj(λ)=t. A matched middle-to-outer displacement
has norm

    (15/16)(1+t²−2t Re(ρ))=1.

For each sign its middle vertex is ρx±, and the two
matched outer points are y± and ρ²y±. In each outer copy
the connector offsets λ and conj(λ) from y₋ are unit
steps to both y₋ and y₊, using y₊−y₋=t. These connectors
couple the two distinct attachment vertices through two
paths of length two. The two middle vertices are one
native unit apart.

Let P be W+W union the native seven-vertex Moser spindle,
as in the prior published native-patch recipe: W is the
sixth roots of unity with zero, and the spindle diamonds
use far points s and σs for σ=(5+rs/3)/6. The replay
independently rebuilds the 22 offsets P. The middle
block is ρ(x₋+P); the first outer block is

    (y₋+P) ∪ (y₊+P) ∪ {y₋+λ, y₋+conj(λ)},

and the last copy is its image under ρ².

## Complete exact checks

Both exact norm formulas agree on all 6,441 unordered
point pairs. There are 114 distinct sites split 46,22,46,
with 100,48,100 edges inside the three blocks and exactly
the four intended cross-copy edges, for 252 total. In
the archived zero-based coordinate order, the cross edges
are (13,56), (31,63), (56,100), (63,82).

Color the middle block by its four native 2-adic residues
relative to x₋, and both outer blocks by their native
residues relative to y₊ with palette labels XOR 2.
The middle source colors are 0 and 1 and both outer
attachment colors are 2. The replay verifies every
unit edge against this ordinary four-coloring, with
class sizes 27,25,33,29. The specified embedded Moser
spindle has seven sites and eleven unit edges; exhaustive
replay rejects all 729 three-color assignments after
fixing its first color to zero. Hence the chromatic
number is exactly four, not merely at most four.

Among the ten marked source/target/connector sites the
exact induced graph has thirteen edges and exactly four
induced pentagons. The checker examines all five-element
subsets of those ten marks and verifies the four
cycles, including all their non-chords. This count
does not claim the full 114-site graph has no other
induced pentagons.

## Rotation-invariant mod-5 screen

The coefficient ring R=Z_(5)[√3,√11,√24599] has the
same mod-5 quotient used in the
[displacement criterion](../three-copy-saturation-150/README.md):
send √3 to T with T²=3, √11 to 1 and √24599 to 2.
Then the same projection gives five colors whenever
all component unit displacements belong to R+iR
after a common rotation. By the
[rotation-invariant screen](../three-copy-pole-control/README.md),
this is equivalent to testing the direction ratios
relative to one unit edge of that component.

Here the unit direction ρ from the middle edge and
the matched cross unit direction u=ρx₊−y₊ lie in
one component. The ratio u·conj(ρ) has constant rational
coefficient (1−t Re(ρ))/2=1051/21660 with valuation −1 at
5, so it is not in R+iR. Independence of the real
radical basis prevents cancellation with another
coefficient. This exact finite graph clears the
rotation-invariant screen but remains four-colorable.

## Optional partition screen for later tests

Given a fixed partition of a finite graph into
individually five-colorable blocks, repeatedly remove
any block having at most four edges to the remaining
blocks, counting crossing edges with multiplicity.
To reinsert one block after the remainder is colored,
fix a valid internal five-color palette and permute
its labels. Each crossing edge forbids at most 4!
of the 5! permutations; four edges cannot exhaust them.
Thus a fully peelable partition proves five-colorability.
Equivalently a nonempty weighted degree-five core is a
necessary screen for a six-chromatic witness with respect
to any such fixed partition. It is not sufficient.
For native 2-adic cosets, the four native residue colors
supply each block's internal palette. This elementary
criterion is about finite partitions; the indefinite
repetition of this pentagon skeleton, or of these
patches, was not tested in this replay.

## Reproduction

```sh
mkdir -p overlay-tmp
export TMPDIR="$PWD/overlay-tmp"
export PYTHONDONTWRITEBYTECODE=1
(ulimit -v 132000; timeout 65s python3 replay.py \
  ../three-copy-finite-stress/fixture.py \
  ../three-copy-saturation-150/replay.py \
  ../three-copy-pole-control/replay.py NEW_OUTPUT)
cmp NEW_OUTPUT/exact-114.json verified/exact-114.json
cmp NEW_OUTPUT/summary.json verified/summary.json
```

The standard-library checker pins three prior actual
project sources and independently generates this fixture
from the printed formulas. It uses generic multiquadratic
products and a separate real/imaginary squared-norm
expansion for every pair. The one guarded run took 1.099 s.
No solver, Lean or Git was used.

See [the stronger fixed-palette filter](BLOCK-FILTER.md) for the exact Hall criterion and the two-block seven-pair result. Run `python3 check.py` to check all 26,333 relevant small forbidden-pair patterns and the sharp eight-pair obstruction. Neither check uses Lean or establishes a new bound for the plane.
