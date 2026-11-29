# A shared first-flip delta for the ID0/m=9 duty

**Exact strengthened occupancy relaxation, not a bound improvement or Lean proof.** This follows the [all-top test](../all-top-flip/README.md), where independent partner choices could use different values of δ=2x₁.

All outward box endpoints are integers. With one compatible choice of the highest-box mode, split its δ interval into integer endpoints and open intervals between consecutive integers. Each open interval is represented by its midpoint. Whether two slots have a potential difference or sum equal to δ is constant on every such atom, since all compatibility intervals have integer endpoints. The model chooses exactly one atom from the global 250-element list, and the chosen top mode must admit it. Atoms represent possible real values, not a claim that the weights themselves lie on a half-integer grid.

For each possible slot and each atom, enumerate compatible distinct anonymous partners, omitting the condition for atoms with a possible fixed-anchor partner. Identical neighbor sets may share one constraint: activation is the sum of the atom indicators for that group (zero or one). If both the slot and its atom are active, one of its neighbors must be occupied. An anchor is always occupied. The earlier top-mode selectors still prevent higher cells from being occupied. This yields 176 selector rows and 13,959 support rows, for 15,838 rows including the original 1,703, and 868 bounds. The prior 338-profile has an isolated slot on each of its 11 possible atoms and no longer satisfies this model.

One bounded solve produced a different feasible occupancy vector, checked against every integer row and bound. Its selected upper box is [342,346]. The common first-flip graph has no isolated vertex only at δ=96, and at δ=96 it has odd connected components (including the three-slot component with anchors 1,43 and cell 175). It therefore has no perfect matching for any compatible δ and cannot come from weights. An independent checker also tests matching by exact recursion. The cheap two-flip central-square hull still intersects cell 111, so it does not itself rule out this vector.

An odd component gives a reusable next cut: conditional on this atom and every slot of the odd component being occupied, at least one feasible outside neighboring slot must be occupied. Otherwise a matching covering the component is impossible. This is stronger than testing each vertex for some partner. The overall nine-weight bounds remain 149–161; nothing here rules out a whole duty.

## Exact replay

Use the prepared prior singleton-sieve archive and the prior all-top `checked/candidate.json`. The new saved vector uses no optimizer in either of these checks.

    sha256sum -c SHA256SUMS
    python3 replay.py PATH_TO_PRIOR_REPLAY PATH_TO_ALL_TOP_CANDIDATE OUT --candidate checked/result.json
    cmp OUT/summary.json checked/summary.json
    python3 audit_candidate.py PATH_TO_PRIOR_REPLAY checked/result.json
