# G510 exact formula bridge WIP

The formula module and its launch path are staged but have no Lean build result yet. `G510Formula.lean` isolates the proposed equality between the imported, exactly ordered DIMACS `core.cnf` and `colourFmla 510 4 edgesNat fixedCols`. It also checks that vertices 0, 3, and 4 form the pinned seed triangle. The equality build requires the exact CNF and edge list. It can run before the kernel LRAT or real-plane imports.

After the serial edge modules have passed, run with the existing pinned `LEAN_PATH` and fresh workspace paths as in [the main replay](README.md).

```sh
bash stage-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat" \
  "$INPUTS/510.vtx" "$INPUTS/510.edge" "$FORMULA_BUILD"
# Reuse hash-matching geometry receipts or rebuild them in this stage.
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" \
  geometry TowerArithmetic ColourCNF G510Points G510Edges{00..10} G510Edges G510AuditGeometry
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" proof core
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" geometry G510Formula
```

The recorded offline build directory is `/var/tmp/codex-hadwiger/formula-build`. It already contains exact input and object receipts for the 1,250-test checked prefix. `formula-stage.log` records the generated hashes and byte-identical transplants. The strict host gate remains active for every Lean process. There is no `core_eq` axiom audit until the formula module itself passes.
