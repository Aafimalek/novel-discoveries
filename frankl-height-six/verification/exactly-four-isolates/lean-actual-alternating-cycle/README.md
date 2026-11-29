# Lean-checked alternating-cycle adapter

`FranklForcingFiber.actual_alternating_cycle_saturates_four_triples` applies the abstract saturated-triples lemma to the star-block design of the candidate union-closed family. Under the statement's small-deficit and explicit alternating-crossing assumptions, the four indicated triple blocks are distinct, every vertex in each is shared by another of the four, and no other triple block meets them.

The crossing is a hypothesis. This result neither proves that the remaining branch must have such a crossing nor eliminates the isolated four-block configuration. It is not a proof of the height-six union-closed sets conjecture.

## Verification

Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) successfully elaborated this exact source with one worker, warnings treated as errors, and a 2,500 MB Lean memory limit. The initial comment “Static draft, uncompiled” was retained so the archived source is byte-for-byte the file checked. The receipt records exit 0 and the axiom audit: `propext`, `Classical.choice`, and `Quot.sound`.

First build the existing [checked prerequisites](../lean-crossing-mates-and-saturated-triples/README.md) with their transitive prerequisites and Mathlib. With their compiled module directories on `LEAN_PATH`, use the same pinned Lean toolchain:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2500 -DwarningAsError=true -o FranklActualAlternatingCycle.olean FranklActualAlternatingCycle.lean
```
