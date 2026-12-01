# The all-used size-17 family is impossible (kernel-checked, unconditional)

**Theorem (K).** `LatinGap.PairEncoding.AllUsedComplete.allUsed_seventeen_impossible`:

    ∀ {D : Design 6}, Linear D → Saturated D → D.card = 17 →
      (∀ x, 2 ≤ freq D x) →
      (∀ i j a b, i ≠ j → freq D (i,a) = 2 → freq D (j,b) = 2 → Used D (i,a) (j,b)) → False

All seventeen diagram exclusions (C01–C17, with C10 = `Pilot`) are discharged in
one Lean environment. `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`
(`logs/allused-complete.log`). The separate import audit `AuditAllUsedComplete.lean` restates
the exact type (`logs/allused-complete-audit.log`; 3.9 s, peak 4.9 GB, `-M11000`).

## Earlier history: one kernel environment for C14–C17

**Kernel-checked (this branch):**
`LatinGap.PairEncoding.FinalFour.allUsed_seventeen_of_earlier`. A linear, saturated
`Design 6` of size 17 with minimum frequency two, in which every pair of degree-two labels in
distinct coordinates is used, is impossible once the thirteen earlier diagrams are known
to have no numbered model. C14, C15, C16 and C17 are all discharged inside one
Lean environment. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`
(`logs/finalfour.log`, peak 4.3 GB, `-M11000`).

Pieces rebuilt for this composition on one toolchain (Lean 4.36.0 `611c117b`
x86-64 Linux, Mathlib `fc4f59e5`, WSL2):

| Case | Refutation | Geometry link | Log |
|---|---|---|---|
| C14 | 59-module source closure rebuilt; all 22 recorded object hashes reproduced byte for byte | `C14Linked` | `logs/c14-linux-rebuild.log` |
| C15 | `replay-case.py 15` from the pinned packet, `replay exit=0` | `stage-geometry.py 15`, all units | `logs/c15-*` |
| C16 | `replay-case.py 16` from the pinned packet, `replay exit=0` | `stage-geometry.py 16 --fast-support` | `logs/c16-*`, `logs/c15-c16-geometry-linux.log` |
| C17 | serial and joined routes (see `../order17-lean-c15-c17`) | `C17Linked` (serial terminal) | `../order17-lean-c15-c17-geometry-link/c17-*.log` |

Shared modules (`FastRupDriver`, `SatGeometryTransport`, `SupportGeometryFast`,
`C14GeometryDeps00–06`) are byte-identical objects across all build directories.

## The thirteen earlier diagrams (done)

C01–C09, C11–C13 and Pilot were built on the project modules
`EulerAllUsedFullGeometry`/`EulerAllUsedConditionalRefutations`. Those clash with the
flattened `C14GeometryDeps` that C14–C17 use. `build_unified.py` rebuilds each case
on shims that re-export `C14GeometryDeps06`, so every case shares one set of base
declarations. C01 already passed on this base (`c01_no_numbered_archive_model`,
standard axioms). `AllUsedComplete.lean` then discharges `earlierThirteen` and states
`allUsed_seventeen_impossible` with no hypotheses beyond the geometry.
All 13 now build on that base (`logs/unified-13-cases-*.{log,jsonl}`, source and object
SHA-256 per module). Two adjustments were needed:

- **Timeouts.** C12 and C13 have large single-module LRAT cores. They are CPU-bound,
  not memory-bound, so the per-module limit was raised to 4 h. C13's core was
  compiled in parallel (`logs/c13-core-parallel.log`, 2,173 s, `coreUnsat` uses `propext` only).
- **Pilot's driver.** The archived `fixtures/Pilot/FactoredCore.lean` inlines a copy of
  the `factored_rup` command, which clashes with `EulerBatch.FactoredDriver` in a
  joint environment. The two bodies differ only in prefixing the current namespace,
  and the Pilot call is at the root namespace. `build_unified.py` therefore replaces it with a
  thin module that imports the shared driver and runs the identical command on the
  same pinned `core.cnf`/`core.lrat`. The resulting declaration names and proof terms are the same.

The other size-17 families, and sizes 14–16, are not covered here. See
`../MINIMUM-18-LEAN-COVERAGE.md`.

## Joined to the degree-two case split (K)

`MinTwoRemaining.lean` (logs/structure-bridge.log) builds the structure modules of
`../order17-lean-structure` on the same shared base. `LatinGap`, `EulerAllUsed`,
`EulerAllUsedProfile` and `EulerAllUsedFrequencies` are shims re-exporting
`C14GeometryDeps06`, because their declarations are already flattened there. The module proves

- `LatinGap.Structure17.not_allUsedCase`: case 1 (`AllUsedCase`) is impossible at size 17;
- `LatinGap.Structure17.minTwo_remaining_cases`: every linear saturated `Design 6` of
  size 17 with minimum frequency two satisfies `TwoNeighborsCase ∨ TwoGroupsCase ∨
  SingleOverlapCase ∨ ZeroOverlapCase`.

Both audit to `propext`, `Classical.choice` and `Quot.sound`.

## Case 2 (two neighbours in one group) joined (K)

`MinTwoAfterQ2.lean` (logs/q2-join.log) imports `MinTwoRemaining` and the families
branch's `Q2Linked`. The 84 q2 objects (`logs/q2-reused-objects.txt`) were built on
Windows from the same sources. Each was verified byte for byte against its build receipt
in `../order17-lean-families/logs/**/receipts.jsonl` before reuse; `FastRupDriver` and
`C14GeometryDeps*` are identical to the Linux objects already on the path. It proves

- `LatinGap.Structure17.not_twoNeighborsCase`: case 2 is impossible at size 17;
- `LatinGap.Structure17.minTwo_cases_after_q2`: every linear saturated `Design 6`
  of size 17 with minimum frequency two satisfies
  `TwoGroupsCase ∨ SingleOverlapCase ∨ ZeroOverlapCase`.

Both audit to `propext`, `Classical.choice` and `Quot.sound`.
