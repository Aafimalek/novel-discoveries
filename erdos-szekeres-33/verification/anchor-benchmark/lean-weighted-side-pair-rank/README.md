# Lean-checked weighted indexing and both pair-ID families for ES33

Lean verifies five reusable indexing facts: the weighted prefix offset
in a list of blocks, the offset in an inclusive consecutive interval,
the unchanged order of the pair and triple generators after regrouping,
and the two-stage weighted rank under a unique parent pair. These lemmas
are part of the proof that the numbered solver encoding implements the
internal combinatorial reduction.

The second module checks the full one-based cap and cup pair-key ranks for all guarded inputs. Triple key ranks, the full external DIMACS bridge, and unsatisfiability remain unproved. Independent finite indexing replay covered 120,240 guarded pair IDs across 1,300 parameter choices; it is not the proof.

Use Lean 4.36.0 with the existing OrientationRank, EndpointConcreteSpec
and numbering-core, SideRankSpec, ActualGoodRows, and LiteralFamilies compiled prerequisites on LEAN_PATH. The JSON audit
pins the exact direct prerequisite object hashes.

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2250 -DwarningAsError=true -o WeightedRank.olean WeightedRank.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -M2250 -DwarningAsError=true -o SidePairRank.olean SidePairRank.lean
```

The strict run exited zero and audited only standard axioms.
