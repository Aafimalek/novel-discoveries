# One kernel environment for the all-used size-17 family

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

## The thirteen earlier diagrams (in progress)

C01–C09, C11–C13 and Pilot were built on the project modules
`EulerAllUsedFullGeometry`/`EulerAllUsedConditionalRefutations`. Those clash with the
flattened `C14GeometryDeps` that C14–C17 use. `build_unified.py` rebuilds each case
on shims that re-export `C14GeometryDeps06`, so every case shares one set of base
declarations. C01 already passed on this base (`c01_no_numbered_archive_model`,
standard axioms). `AllUsedComplete.lean` then discharges `earlierThirteen` and states
`allUsed_seventeen_impossible` with no hypotheses beyond the geometry.
This README will record that result once the build finishes.

The other size-17 families, and sizes 14–16, are not covered here. See
`../MINIMUM-18-LEAN-COVERAGE.md`.
