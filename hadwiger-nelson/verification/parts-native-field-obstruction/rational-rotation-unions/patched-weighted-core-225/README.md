# Patched weighted-core control: chromatic number four

The optional wheel, spindle and bridge refinement of the [184-site plan](../connected-weighted-core-184/PLAN.md) has now been checked with exact arithmetic. It is a negative result for this particular construction, not a new bound for the plane. The chromatic number is four for both the full 225-site graph and its main 213-site component.

The replay starts with the pinned 184-site core. The translated wheel-spindle patches add 29 distinct sites. The bridge formula adds 12 distinct sites and six new edges. Every one of these six new edges is a separate two-site connected component, with neither endpoint attached to the previous core or the patches. The two old bridge edges remain in the main component. The 213-site main component has 263 edges. Overall the replay compares 25,200 squared distances in two exact formulas and finds 269 unit edges.

When each copy is split into its native connected components, the three main components have 31, 107 and 75 sites. Their weighted block 5-core survives, and the same two actual unit directions still fail the rotation-invariant mod-5 screen. The wheel and bridge incidence certifies only the obstruction to the restricted residue-constant coloring on the **full** graph. That particular bridge argument does not survive discarding the six detached edges.

The vertex graph has degeneracy three. Reversing the minimum-degree deletion order gives a checked four-coloring, with full graph classes of size 101, 105, 16 and 3. For the lower bound, in any three-coloring the two adjacent middle vertices of a spindle diamond force its two nonadjacent tips to share the third color. The two diamonds therefore force the two noncentral tips to share the center's color, but they are adjacent. All these edges are checked exactly and the spindles are in the main component. No SAT search or Lean verification was required or claimed.

## Reproduce

Unpack `verification-source.tar.gz`, then run:

```sh
sha256sum -c SHA256SUMS
PYTHONDONTWRITEBYTECODE=1 python3 refined.py input/old.json input/fixture.py input/local.py input/pole.py OUT
cmp OUT/graph.json verified/graph.json
cmp OUT/summary.json verified/summary.json
```

Archive SHA-256: `10f62e99d544cee6bcb38db4e479fa2f782cc21953ba483cc6218dc3a0a1dfa2`.
