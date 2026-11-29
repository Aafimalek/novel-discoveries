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

## Stage the complete negative-phase profile

The whole-profile stage checks the serial stage's input and module hashes, checks each imported clause against the exact numbered original or prior learned row, and verifies that each hint is available in its new module. It produces 33 independent local modules and 33 composition links covering the pinned trace's 31,451 additions and 5,207,857 hints. The terminal learned row is 51512. The manifest provides exact source hashes. Staging does not check proofs in Lean.

```sh
python3 stage-profile.py "$CORE_BUILD" "$PARALLEL_BUILD"
bash build-profile.sh "$LEAN_BIN" "$CORE_BUILD" "$PARALLEL_BUILD" local LocalC17KernelTerminal
```

The terminal local implication was checked on Lean 4.36.0 from 4,139 seed clauses, using 520 additions and 91,986 hints. It took 85.30 seconds and peaked at 1,440,100 KiB RSS. Its empty-clause theorem audits to `propext`, `Classical.choice`, and `Quot.sound`. Independent `lrat-check` also verified the dense local trace against the seed CNF. The commands and hashes are in `profile-local-terminal.log` and `profile-terminal-lrat-check.log`.

Once capacity is available, omit the final argument of the build command to check all independent local modules. `C17_JOBS=2` runs at most two local processes. With those modules checked, run `bash build-profile.sh "$LEAN_BIN" "$CORE_BUILD" "$PARALLEL_BUILD" link` to build the serial composition links and print the final axiom audit. The full composition is an open checkpoint for this runner.

## Join a checked serial prefix

Given an audited serial run through band `K` on the 160,000-hint schedule, stage just its suffix with `python3 stage-profile.py "$CORE_BUILD" "$PARALLEL_BUILD" --after-band "$K"`. Build that stage with the same `local` and `link` commands. The first link imports the selected serial band's kernel object and checks it against the serial run's build receipt. Earlier learned clauses resolve directly to their checked serial proof names.

`bash run-tail-worker.sh "$LEAN_BIN" "$CORE_BUILD" "$PARALLEL_BUILD"` runs one worker from the last band toward the current serial frontier. The worker locks the stage, resumes local objects with matching SHA-256 receipts, and stops when the serial run already covers its next band. Keep its script files fixed during the run. When the serial frontier advances, use `python3 stage-profile.py "$CORE_BUILD" "$NEW_PARALLEL_BUILD" --after-band "$K" --reuse-local "$PARALLEL_BUILD"`. It checks every local module input and the object receipt before transplanting an already checked module.

Local band 32 and the terminal local proof both rebuilt cleanly and moved into a new stage that joins serial band 10. Band 32 took 131.82 seconds and peaked at 1,611,048 KiB RSS. Both object hashes were verified in the new stage. The logs are `profile-local-band32.log` and `profile-reuse.log`.

The reduced hybrid example imports checked serial band 1 and independently checked local smoke band 2. It proves `Euler.ParallelSmoke.through14042Hybrid`, with the same exact statement and standard axioms as the original smoke theorem. Its internal output declaration has a fresh ID so the kernel cannot reuse the serial theorem for that clause.

```sh
python3 stage_smoke.py "$INPUTS/c17.core.cnf" "$INPUTS/c17.lrat" "$SMOKE_BUILD" --hybrid
export LEAN_PATH="$SMOKE_BUILD:$CORE_BUILD:$LEAN_PATH"
"$LEAN_BIN" -j1 -M2000 -DwarningAsError=true -R "$SMOKE_BUILD" \
  -o "$SMOKE_BUILD/SmokeHybrid.olean" "$SMOKE_BUILD/SmokeHybrid.lean"
```

The hybrid command assumes `build-smoke.sh` has checked `SmokeBand2` and the serial replay has checked band 1. The hybrid log records the checked serial object hash and the final axiom audit.
