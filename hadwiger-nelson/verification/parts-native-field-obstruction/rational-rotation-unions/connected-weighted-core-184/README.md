# Exact connected weighted-core skeleton: 184 sites, chromatic number two

This is the bounded exact replay of the spine-only part of the
[connected weighted-core plan](PLAN.md).
It gives a negative control: the graph is connected, defeats
the rotation-invariant mod-5 displacement filter, and has a
nonempty weighted block 5-core, yet is bipartite. The optional
wheel/spindle patches and refined bridge pairs were not added
or tested.

## Checked geometry

The construction uses five exact anchor rhombi in three copies
with native unit spines connecting every successive anchor in
each copy. The complete replay checked all 16,836 unordered
squared norms in two exact formulas. It found 184 distinct sites
split into native connected blocks of 22, 97, and 65 vertices.
The actual graph has 196 unit edges. Of these, 181 are native
and exactly 15 are cross-copy edges, all of them intended.

The entire graph is connected. Each pair of the three connected
native blocks has exactly five actual cross edges, so each block
has weighted degree ten. No block is peeled by the weighted
degree-at-most-four rule. This is genuinely a nonempty weighted
block 5-core, even if native blocks are first split into ordinary
connected components. In contrast, the usual vertex 5-core is
empty; the archive records its peeling order.

The component has the actual direction 1 between A₀ and B₀
and the actual direction γρ⁻² between B₁ and C₁, of rational
coefficient valuation −1 at 5. Both are unit directions.
Their ratio therefore excludes the rotation-invariant mod-5
criterion. The checked graph can still be colored directly
with four native residue colors (class sizes 45,49,45,45).

## The exact chromatic number is two

The five four-cycles have 20 distinct anchors. Between
consecutive anchors on each of the three paths, the native
spine steps have lengths 4,24,16 respectively (numbers of
edges). The maximum count of 184 sites is attained, so all
164 non-anchor path positions are distinct and separate from
the 20 anchors. Thus the five within-rhombus A–B edges plus
four batches of (4+24+16) spine edges are exactly 181
distinct native edges. Adding the 15 join edges accounts for
all 196 edges in the checked exact graph. No unexpected edge
can obstruct the following two-coloring.

For every index u, assign colors 0 to Aᵤ,Cᵤ and 1
to Bᵤ,Dᵤ. Alternate along each native spine between
consecutive anchors (all three spine lengths are even).
The anchor four-cycles and every spine edge are proper.
There is at least one edge, so the matching lower bound
is two. This argument uses the exact checked edge counts
and witness recipe; the archive separately stores the
explicitly replayed four-color vector.

## Reproduction

From this directory:

```sh
mkdir -p overlay-tmp
export TMPDIR="$PWD/overlay-tmp"
export PYTHONDONTWRITEBYTECODE=1
(ulimit -v 132000; timeout 65s python3 replay.py \
  ../three-copy-finite-stress/fixture.py \
  ../three-copy-saturation-150/replay.py \
  ../three-copy-pole-control/replay.py NEW_OUTPUT)
cmp NEW_OUTPUT/exact-core.json verified/exact-core.json
cmp NEW_OUTPUT/summary.json verified/summary.json
```

The replay uses only standard-library exact rational arithmetic,
pins its three dependencies, and checks every intended path
step, both graph norm formulas, block connectivity, actual
block weights, vertex peeling and the residue coloring.
The one guarded run took 2.671 s. No Lean, SAT, Git, optional
refinement, or additional candidate query was run.
