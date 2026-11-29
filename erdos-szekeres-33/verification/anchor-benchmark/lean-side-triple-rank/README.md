# Lean-checked cap and cup triple-state IDs

Lean 4.36.0 verifies
`ES33.EndpointConcrete.SideRankSpec.tripleIds_correct`:
the closed-form one-based dictionary indices agree with the actual
generated cap and cup state keys under the stated guards for lengths
at least four, for arbitrary `n A B`. It uses the previously checked
weighted and pair-key ranks. Length three is the separate orientation-sign
alias, not a new dictionary entry here.

Warnings were treated as errors. The axiom audit uses only
`propext`, `Classical.choice`, and `Quot.sound`. The independent
finite indexing comparison is corroboration, not the Lean proof.
This does not yet match the external DIMACS file, verify a solver
certificate, or solve the 33-point problem.

With the compiled SidePairRank and its checked prerequisites on LEAN_PATH:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2250 -DwarningAsError=true -o SideTripleRank.olean SideTripleRank.lean
python3 replay_triple_finite.py
```
