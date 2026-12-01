# Sizes 14, 15 and 16 in Lean

Goal: every linear saturated `Design 6` (maximal partial arrangement of Euler's 36 officers)
has at least 17 words. Together with the size-17 work this gives the minimum 18.

## Status

| Size | Theorem | State |
|---|---|---|
| 14 | `LatinGap.Small.card_ne_14`, `fifteen_le` (`SmallCard14`) | Kernel-checked, one environment |
| 15 | `LatinGap.Small.card_ne_15`, `sixteen_le` (`SmallCard15`) | Kernel-checked, one environment |
| 16 | `LatinGap.Small.card_ne_16`, `seventeen_le` (`SmallCard16`) | Kernel-checked, one environment |

`seventeen_le : ∀ D : Design 6, Linear D → Saturated D → 17 ≤ D.card`.

Every built theorem prints only `propext`, `Classical.choice`, `Quot.sound`. Build logs with
source SHA-256 hashes are in `logs/` and `cases/*/`.

All three sizes also build on the flattened size-17 base (`join17.sh`,
`logs/wsl-join17-s14-s15.log`, `logs/wsl-join17-s16.log`): `LatinGap` is the shim
`LatinGapShim.lean` (`import C14GeometryDeps06`), whose object is byte-identical to
`/var/tmp/claude-c17/structure/LatinGap.olean`; the kernel-band objects are reused because
`FastRupDriver.olean` is byte-identical to the size-17 one. Objects: `/var/tmp/claude-small/olean17`
(with `/var/tmp/claude-c17/c14` and `/var/tmp/claude-small/olean` on `LEAN_PATH`).

## How a case is proved

1. `min_freq_one_or_two` (`SmallMinFreq`): below size 18 the minimum frequency `m` is 1 or 2.
2. `exists_normal` (`SmallRelabel`): relabel so that `(0,0)` has frequency `m`, its words are
   `(0,k,k,k)`, and the other labels are sorted by frequency (`Normal D m`).
   Extra normalizations (each kernel-checked, each with its own validity predicate):
   - `SmallCoordSort` (m = 1): coordinates 1..3 sorted by `f(g,0)` (`ValidC`).
   - `SmallAnchorSym` (m = 2): `f(1,0)` least among the six labels next to the anchor
     words, `f(2,0) ≤ f(3,0)` (`ValidS`).
   - `SmallMinHighs` (m = 2): additionally coordinate 0 has the fewest labels of
     frequency ≥ 3 (`ValidM`).
3. `gen.py` writes a CNF whose variables have fixed meanings (`val D` in `SmallSemantics`).
   Every clause family has a Boolean checker and a soundness theorem: `okClause`
   (`SmallSemantics`), matching rows (`SmallMatchLink`, `SmallMatching`), t5 rows
   (`SmallT5`: an unused perfect matching next to a frequency-one anchor forces
   `f(k,0) ≤ N − 15`), coordinate sorting, anchor symmetry, min-highs.
4. The solver proof is pure RUP: `kissat --plain` + `drat-trim`, or CaDiCaL 2.1.3 `--lrat`
   + `trimlrat.py` (backward trim). `renumber.py` puts it on its core; `lrat-check` checks
   it. `stage.py` turns the core into Lean modules (`FastRupDriver` bands) and
   `rup_core_check` (`SmallCheck`) proves that **every core clause passes the checker** by
   kernel evaluation. No archived formula row is trusted.
5. Case splits (`SmallCases` and the analogues in the files above): a case formula adds the
   unit clauses of a cube; its refutation proves the negated cube valid. A cover formula
   uses the negated cubes as lemma clauses and proves the empty clause, hence `no_design`.
   `stage.py --cube/--lemma/--csort/--asym/--mh` and `case.py` generate both sides; a
   lemma `NAME!` (plain `Valid`) or `NAME~` (`ValidS`) is lifted into a stronger cover.

## Size 16

`SmallCard16`: minimum frequency one by `S16M1TCOVER.no_design`, two by
`S16M2TCOVER.no_design`. All formulas use `--all-thr` (thresholds over every other
coordinate, `SmallAllThr`), solved by CaDiCaL 2.1.3 `--lrat` and trimmed by `trimlrat.py`;
`lrat-check` VERIFIED; about 12M RUP hints in total (`cases/s16m*t*`).

| m | Cases (cube) | Extra normalization | Hints |
|---|---|---|---|
| 2 | group-0 profiles (4), (3,1), (2,2), (2,1,1) | anchor symmetry, min-highs | 0.24M, 0.93M, 1.7M, 2.2M |
| 2 | (1,1,1,1) split by `f(1,0),f(1,1)`, then `f(2,·)`, `f(3,·)` (9 cubes) | same | 6.4M |
| 2 | cover (13 lemma clauses) | same | 3.8k |
| 1 | `f(3,0) ≥ 2` | coordinate sort, t5, matching | 0.5M |
| 1 | isolated anchor word, split by group profiles (6 cubes) | same | < 0.06M |
| 1 | isolated, coordinates 0..2 all frequency 3 | pinned words (`SmallIsoPin`) | 66k |
| 1 | cover (8 lemma clauses) | same | 44k |

Lessons (numbers measured here): kernel replay costs about 25 min per million hints;
band objects about 370 bytes per hint, and importing reads them in full, so one
environment holds about 25M hints under `-M11000`. The partner-only threshold encoding
needed about 130M hints for size 16 (cases `s16m2p4`, `s16m2sp31` were built that way and
are superseded); thresholds over all coordinates and the pinned words cut this to 12M.
`SmallRupDriver` (subterm sharing) gives byte-identical objects and was dropped again.

## Scripts (run in WSL)

- `solve-case.sh NAME SIZE M [gen.py opts]`, `solve-cnf.sh NAME CNF [SOLVER]`: solve, trim,
  check (`SOLVER`: `kissat`, `cadical-lrat`, ...).
- `shrink-case.sh NAME ROUND`: re-solve the length-sorted core to shrink the proof.
- `stage.py`, `build-case.sh OUT STAGE [FIRST]` (`BUILD_SCRIPT=build-wsl.sh`),
  `build-wsl.sh OUT MODULE[=SRC]...` (`LEAN_MEM` sets `-M`, default 2450;
  `LEAN_EXTRA_PATH` adds object directories).
- `join17.sh`: rebuild link modules on the flattened size-17 base.
- `pipeline/`: case chains (`casechain.sh`), command queues (`cmdq.sh`), proof queues
  (`proofq.sh`), covers (`cover.sh`, `cover_m2.sh`), final composition (`final16.sh`,
  `final_all.sh`), cube specs (`spec2ints.py`).
- Scratch: `/var/tmp/claude-small` (stages in `stage/`, objects in `olean/`, joined objects
  in `olean17/`).
