# Lean verification of the real nine-weight lower bound 149

The final theorem is `NineSeparatedSubsetSums.separated_nine_at_least_149`.
It applies to any nine positive real weights, with no ordering or
integer assumption. If all distinct labeled subset sums differ by
at least one, at least one weight is at least 149. This does **not**
identify the exact real optimum. The independent integer witness at
161 gives the other end of the current range.

## What is checked

The real bridge forces a hypothetical maximum below 149 into the
exact integer cap 148. The previously checked integer certificates
cover all allowed second-largest weights through 147; the final
assembly discharges the entire range and makes the real theorem
unconditional within its stated hypotheses. See:

- [Generic range dispatch](GenericAssembly147.lean)
- [Full real theorem](LowMemoryRealAssembly147.lean)
- [Independent theorem and axiom audit](AuditLowMemoryRealAssembly147.lean)
  and [its full output](audit.log)

The proof uses only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` axioms. There is no `sorryAx`, native-computation
axiom, or project-specific axiom in the final theorem.

The written paper uses the published integer optimum, while the
formal theorem verifies the exclusion needed at cap 148 within Lean.
The proof modules were checked on the pinned workspace, and the
final assembly and separate audit both loaded those objects.
The distributable archive below contains the entire local source
dependency closure, not prebuilt object files. We have not yet rerun
every module from a completely empty extracted directory.

## Replay from source

Use Lean `4.36.0` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its matching dependencies.
Obtain the parts of the source archive in the `source-parts/` directory
in sorted order. Check `SOURCE_PARTS.sha256` and reconstruct:

```sh
sha256sum --strict -c SOURCE_PARTS.sha256
cat source-parts/source-*.part > lean-real-149-source.tar.gz
sha256sum --strict -c SOURCE_ARCHIVE.sha256
mkdir lean-real-149-source
tar -xzf lean-real-149-source.tar.gz -C lean-real-149-source
cd lean-real-149-source
MATHLIB_LEAN_PATH=/absolute/path/to/compiled/mathlib-and-dependency-library-dirs \
  bash replay-clean.sh
```

Provide the colon-separated Lean library directories for the pinned
built Mathlib and all its dependencies as `MATHLIB_LEAN_PATH`. The
replayer checks SHA-256 and the exact source import order, compiles
the modules serially, and writes the final theorem and its axioms to
`replay-logs/final-audit.log`. This is a long rebuild; the frozen
source closure contains 10,440 Lean files including the final audit.
The earlier kernel-checking record was produced without Codex.

### Strict replay on a shared Windows host

In WSL, pass the fresh extracted tree and the pinned Lean binary to
`replay-clean-guarded.sh` from this directory. It uses the unchanged
frozen replayer with one Lean worker, a 2450 MiB Lean limit, and warnings
treated as errors. Each check waits for at least 2,500,000 KB of free
Windows memory before starting its per-module timeout.

```sh
MATHLIB_LEAN_PATH=/absolute/path/to/pinned/objects \
  bash replay-clean-guarded.sh /absolute/path/to/extracted/source /absolute/path/to/lean
```

The [strict replay checkpoint](clean149-start.log) records the fully
verified archive and import inventory, a strict check of `SignedMoment`
from an empty extracted tree, and the restart after fixing a launcher
input-stream issue. The full clean rebuild and new terminal axiom audit
are pending. Only set `RESUME=1` on an interrupted run of the same frozen
release in the same guarded build directory.

The first strict run of the unmodified archive passed `SignedMoment`
and stopped at `PairPackingDual` because Lean 4.36 deprecates `if_neg`.
In another empty extraction, after checking the original manifest, run
`python3 -B stage-lean436-ite-compat.py /absolute/path/to/extracted/source`
before the guarded replay. This compatibility step replaces eight uses
of core conditional lemma aliases in five files. The terminal theorem,
its audit, and the 10,440-entry build order retain their original bytes.
The [compatibility receipt](clean149-ite-compat.log) pins this derivative
manifest. The strict replay of the derivative remains pending.

After the alias update, the strict run passed its first three modules.
`SubsetMask` then flagged two unused simp arguments and an unnecessary
`simpa`. The pinned `stage-lean436-lint-fixes.py` step applies the
compiler's proof-local repairs after `stage-lean436-ite-compat.py`.
The repaired `SubsetMask` and all prerequisites for the first packed
four-point table passed in the same strict replay. The first packed
anchor part also passed, for a strict prefix of 16 modules. The second
anchor part hit Lean's 2450 MiB interpreter limit. See the [prefix
receipt](clean149-strict-prefix.log). The final clean audit is pending.

To replay the high-memory `FourPoint113Anchor0Part1` under the same cap,
run `python3 -B stage-split-fourpoint113.py "$STAGE"` after the two
compatibility steps and before Lean reaches that module. It partitions
the finite indices 117–233 into five kernel checks and proves the
original statement by reindexing. All five chunks and the original
statement passed with strict settings. The [split replay receipt](clean149-fourpoint113-split.log)
pins the derivative manifest and the six checked objects. This gives
22 checked modules of the 10,445-entry derivative. The remainder and
terminal 149 audit are pending.

The next strict replay passed `FourPoint113Anchor0Part2` and reached the
interpreter limit in `FourPoint113Anchor0Part3`. The same generator now
accepts `--part 3`. All five chunks and the unchanged aggregate
statement passed at the same memory cap. The aggregate axiom audit
lists `propext` and `Quot.sound`. The strict prefix now covers 29 of
10,450 modules. To continue that prefix, set `RESUME=1` and call the
guarded replay on the same stage. [Replay receipt](clean149-fourpoint113-part3-prefix.log)

After removing one redundant simp argument in `FourPointBudget`, that
theorem and `FourPoint113Budget0` passed the strict replay. Apply
`stage-lean436-lint-fixes.py` before rebuilding those modules. The
guarded build has reached a prefix of 31 modules. [Budget receipt](clean149-fourpoint-budget.log)

`FourPoint113Anchor1Part0` also passed in the guarded build. The next
part hit the interpreter limit, then passed in five smaller checks and
an unchanged aggregate theorem. On a fresh stage, run
`python3 -B stage-split-fourpoint113.py "$STAGE" --anchor 1 --part 1`
before the build reaches it. The aggregate uses only `propext` and
`Quot.sound`. This checkpoint covers 38 of 10,455 modules.
[Anchor 1 receipt](clean149-fourpoint113-anchor1.log)

The resumed build also checked the unchanged `FourPoint113Anchor1Part2`.
This brings the strict prefix to 39 modules. The next original part,
`FourPoint113Anchor1Part3`, exceeded the interpreter cap. The final 149
audit remains pending. [Part 2 receipt](clean149-fourpoint113-anchor1-part2.log)

A separate fresh replay rebuilt the prefix from an empty extraction. It
split `FourPoint113Anchor1Part3` (indices 351–468) into five checks of at
most 24 indices and proved the unchanged statement by reindexing. On a
fresh stage, run both staging scripts, then the four splits
`--anchor 0 --part 1`, `--anchor 0 --part 3`, `--anchor 1 --part 1` and
`--anchor 1 --part 3`. The chunks use only `propext`. The aggregate uses
`propext` and `Quot.sound`. The objects for the shared prefix are
byte-identical to the earlier receipts. The next module, `FinalTwoSearch`,
failed on Lean 4.36's `push_neg` deprecation. `stage-lean436-lint-fixes.py`
now replaces it with `push Not`, the replacement that Lean's deprecation
message names. The repaired module passed.
This strict prefix covers 49 of 10,460 modules. The terminal 149 audit
remains pending. [Fresh replay receipt](clean149-claude-anchor1-part3.log)

The resumed run then hit the interpreter cap in
`PairPackedThirdTest112_10`. `stage-split-pairpackedthird.py` adds the
module `PairPackedFourthSplit`. It proves that a third-weight shard is
false when every branch over the fourth weight is false. Its axioms are
`propext` and `Quot.sound`. The 12 branches of shard (112, 10) are checked
in three `decide +kernel` chunks, and the original statement follows from
them. On a fresh stage, run
`python3 -B stage-split-pairpackedthird.py "$STAGE" --a 112 --t 10` after
the FourPoint splits. All 28 `PairPackedThirdTest` modules and
`PairPackedShard112Split` then passed. This strict prefix covers 96 of
10,464 modules. The terminal 149 audit remains pending.
[PairPackedThirdTest receipt](clean149-claude-pairpackedthird.log)

`Cube` then exceeded the cap while loading imports. Under Lean 4.36 on
Linux, `import Mathlib.Tactic` alone exceeds 2450 MiB. Every other
Mathlib import of the closure loads together in about 1.8 GB. The new
`stage-lean436-narrow-imports.py` replaces the umbrella in five modules
with `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring` and
`Mathlib.Tactic.NormNum`. `GapBlock` previously received `FloorRing ℝ`
only through the umbrella, so it now imports `Mathlib.Data.Real.Archimedean`.
The narrower environment made one `change` in `Cube` a no-op, and that
line is removed. Theorem statements keep their bytes. The lint step
also replaces the deprecated `if_true` and `if_false` in `ProjectionLift`.
It omits an unused section instance from one private lemma in `FinsetSlab`.
Run the narrowing script after the two compatibility steps. A fresh
extraction staged this way reproduces the replay manifest byte for byte.
This strict prefix covers 107 of 10,464 modules. A `sorryAx` line in the
receipt belongs to the rejected first `GapBlock` attempt. The verified
module uses only the three standard axioms. The terminal 149 audit
remains pending. [Import narrowing receipt](clean149-claude-import-narrowing.log)

`FractionReflect` and `Profile158` also lost a declaration that the
umbrella had supplied. The narrowing step now gives the four unbuilt
narrowed modules `Mathlib.Data.Real.Archimedean`. It imports
`Mathlib.Tactic.IntervalCases` into `Profile158` and
`Mathlib.Tactic.Tauto` into `RoundedNoCollision`. The lint step removes
no-op `<;> ring` calls and one unused binder in `CriticalLiftedStep`. On a
fresh extraction, run `stage-lean436-ite-compat.py`, then
`stage-lean436-narrow-imports.py`, then `stage-lean436-lint-fixes.py`,
then the splits. The strict serial replay passed 114 modules this way.
`Profile158` then exceeded the frozen replayer's default per-module
timeout of 300 s while CPU-bound.

**Relaxed limits from module 115 on.** On 2026-12-01 the user relaxed
the memory cap and the timeout for the rest of this rebuild. Lean, Mathlib,
the theorem statements, the staged inputs and the accepted axioms stay
pinned. `replay-parallel.py` checks each module as `replay-clean.sh`
does, with `-j1` and warnings as errors. It produces the same object,
log and `.ok` receipt. A module starts only after every project module
it imports has a receipt. Up to four modules run at once. Each starts at
`-M2450` and a 3600 s timeout. A module that exceeds the memory limit is
retried once at `-M6000`. One that times out is retried once with 14400 s.
The running `-M` values total at most 10,000 MiB. A process starts only
when WSL MemAvailable exceeds its `-M` plus 1 GiB.
`parallel-ledger.tsv` records the `-M`, timeout, time, peak RSS and
hashes of every module checked after this change. Modules 1–114 passed
in the strict serial replay at `-M2450` with the 300 s timeout.

The parallel replay found the same strict-lint pattern in 494 generated
packed certificates. They wrote `by dsimp [z] <;> omega` where `dsimp`
leaves one goal. `stage-lean436-packed-lint.py` replaces `<;>` with `;`
in exactly those modules. A digest pins the set of 494 inputs. Run it
after `stage-lean436-lint-fixes.py`. Several generated shards stopped at
about 2.5 GB with a stuck kernel reduction. `CachedThird117Part4` passes
at `-M6000`. The replayer therefore retries any failure that peaked at 90%
of its `-M` at `-M6000`.

**Parallel checkpoint.** By 17:07 on 2026-12-01, 5,126 of the 10,464
modules carried receipts. Modules 1–114 passed in the strict serial
replay. Of the 4,998 ledger rows after that point, 4,968 modules passed
at `-M2450` and 30 needed `-M6000`, all with a 3600 s timeout. The ledger
lists every module with its `-M`, time and hashes. `Profile158` took
734 s at `-M2450`. Further strict-lint repairs, all in
`stage-lean436-lint-fixes.py`, cover two cached-shard reindexing proofs,
one unused simp argument in `CachedSearchTree` and two no-op tactics in
`RealReduction`. The axiom audit covers every `#print axioms` result in
the verified logs. It finds only `propext`, `Classical.choice` and
`Quot.sound`. The terminal 149 audit remains pending.
[Parallel receipt](clean149-claude-parallel.log),
[ledger](clean149-claude-parallel-ledger.tsv)

### Fresh rebuild completed (2026-12-01)

The fresh rebuild checked all 10,463 modules of the staged derivative and
the terminal audit from an empty extraction. The audit's output matches
the archived [audit.log](audit.log) byte for byte, except for that log's
`EXIT` line. This covers the statement of
`NineSeparatedSubsetSums.separated_nine_at_least_149`, its proof term and
its axioms `[propext, Classical.choice, Quot.sound]`. The terminal audit
ran at `-M2450`. The axiom audit covers 33,836 `#print axioms` results in
the verified logs. It finds only those three axioms. The staged closure
contains no `sorry`, `native_decide`, `implemented_by`, `extern` or
`axiom` declaration.

Limits: modules 1–114 passed at the strict `-M2450`, 300 s, serial
setting. The other 10,349 modules passed under the user-approved relaxed
replay. Of those, 10,300 passed at `-M2450` and 49 needed `-M6000`, all
within 3600 s. Only `Profile158` took longer than 300 s (734 s). The
ledger lists each module.

Relative to the frozen archive, the derivative changes 25 hand-written
modules and 494 generated packed certificates. It also adds 24 split
modules and an updated build order. The changes are deprecated-name
updates, strict-lint repairs, narrower Mathlib imports and memory splits.
Each one is pinned by a staging script. The audit file,
`LowMemoryRealAssembly147` and `GenericAssembly147` are unchanged. To
reproduce it, extract the archive and run `stage-lean436-ite-compat.py`,
`stage-lean436-narrow-imports.py`, `stage-lean436-lint-fixes.py` and
`stage-lean436-packed-lint.py`. Then run the four `stage-split-fourpoint113.py`
splits and `stage-split-pairpackedthird.py --a 112 --t 10`. Finish with
`replay-parallel.py`.

This rebuild independently checks the archived lower bound 149 under
Lean 4.36. It does not touch the open range between 149 and the integer
witness at 161. [Final receipt](clean149-claude-final.log),
[parallel receipt](clean149-claude-parallel.log),
[ledger](clean149-claude-parallel-ledger.tsv)
