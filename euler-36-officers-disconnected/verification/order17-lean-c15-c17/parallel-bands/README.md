# Independent C17 RUP bands

`Euler.ParallelSmoke.through14042` proves that the exact ordered C17 core entails the DIMACS unit `-1381` at raw row 14042 of the pinned negative-phase trace. Lean's literal index is zero-based, so the conclusion prints as `Batch.C17.core.cnf.proof (Sat.Clause.cons (Sat.Literal.neg 1380) Sat.Clause.nil)`. The axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. This experiment checks one prefix consequence of the core.

The stage script extracts the transitive RUP dependencies of row 14042, with a split before row 14005. The first band checks 14 additions from 45 seeds using 273 hints. The second checks seven additions from 14 seeds using 23 hints. Their Lean modules share the RUP driver and can build independently. The second module assumes its own balanced seed formula, which includes 14 clauses produced by the first. The composition module proves the original core entails each band seed formula, by checking the original clauses and the crossing clauses and combining their entailments along the balanced conjunction tree. Each export uses a kernel-checked theorem of implication composition. An incorrect interface clause fails kernel type checking.

Use the pinned Linux Lean and Mathlib build described in the [parent replay](../README.md). The reported run used GNU `timeout` and at most two local Lean processes for this small dependency cone. The upstream original-core cache can be rebuilt from the input packet with `replay-case.py --max-bands 0`.

```sh
tar -xzf ../euler-c15-c17-pinned-inputs.tar.gz -C "$INPUTS"
(cd "$INPUTS" && sha256sum -c SHA256SUMS)
python3 ../replay-case.py 17 "$INPUTS/c17.core.cnf" "$INPUTS/c17.lrat" \
  "$CORE_BUILD" --lean "$LEAN_BIN" --profile length-stable-negative \
  --hints 160000 --cache-size 3072 --timeout 240 --max-bands 0
bash build-smoke.sh "$LEAN_BIN" "$INPUTS/c17.core.cnf" "$INPUTS/c17.lrat" \
  "$CORE_BUILD" "$SMOKE_BUILD"
```

`INPUTS` must exist. Use fresh paths for `CORE_BUILD` and `SMOKE_BUILD`. The existing independent C replay of the complete pinned LRAT is recorded in the parent directory. `smoke-replay.log` records the input hashes, exact conclusion, axiom audit, and hashes of generated sources and band inputs.
