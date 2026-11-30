# Sizes 14, 15 and 16 in Lean

Goal: every linear saturated `Design 6` (maximal partial arrangement of Euler's 36 officers)
has at least 17 words. Together with the size-17 work this gives the minimum 18.

## Status

| Size | Theorem | State |
|---|---|---|
| 14 | `LatinGap.Small.card_ne_14`, `fifteen_le` (`SmallCard14`) | Kernel-checked |
| 15 | `LatinGap.Small.card_ne_15`, `sixteen_le` (`SmallCard15`) | Kernel-checked |
| 16 | `card_ne_16`, `seventeen_le` (planned `SmallCard16`) | In progress (see below) |

Every theorem prints only `propext`, `Classical.choice`, `Quot.sound`. Build logs with source
SHA-256 hashes are in `logs/` and `cases/*/`.

## How a case is proved

1. `min_freq_one_or_two` (`SmallMinFreq`): below size 18 the minimum frequency `m` is 1 or 2.
2. `exists_normal` (`SmallRelabel`): relabel so that `(0,0)` has frequency `m`, its words are
   `(0,k,k,k)`, and the other labels are sorted by frequency (`Normal D m`). For `m = 1`,
   `exists_coordSorted` (`SmallCoordSort`) also sorts coordinates 1..3 by `f(g,0)`.
3. `gen.py` writes a CNF whose variables have fixed meanings (`val D` in `SmallSemantics`).
   Every clause family has a Boolean checker and a soundness theorem:
   `okClause` (`SmallSemantics`), matching rows `okClauseM` (`SmallMatchLink`,
   `SmallMatching`), t5 rows `chkT5` (`SmallT5`), coordinate sorting `chkCoordSort`.
4. The solver proof (`kissat --plain`, pure RUP) is trimmed by `drat-trim`, renumbered onto
   its core (`renumber.py`) and checked by `lrat-check`. `stage.py` turns the core into Lean
   modules: `rup_core` (core as a tree), input clauses, RUP replay bands (`FastRupDriver`),
   and `rup_core_check` (`SmallCheck`), which proves that **every core clause passes the
   checker** by kernel evaluation. No archived formula row is trusted.
5. Case splits (`SmallCases`): a case formula may add the unit clauses of a cube; its
   refutation proves the negated cube valid (`valid_of_cube`). A cover formula uses these
   negated cubes as lemma clauses (`valid_of_lemmas`) and proves the empty clause.
   `stage.py --cube/--lemma/--csort` and `case.py` generate both sides.

## Scripts (run in WSL)

- `solve-case.sh NAME SIZE M [gen.py opts]`, `solve-cnf.sh NAME CNF`: solve, trim, check.
- `shrink-case.sh NAME ROUND`: re-solve the length-sorted core to shrink the proof.
- `stage.py`, `build-case.sh OUT STAGE [FIRST]` (`BUILD_SCRIPT=build-wsl.sh`),
  `build-wsl.sh OUT MODULE[=SRC]...` (`LEAN_MEM` sets `-M`, default 2450).
- Scratch: `/var/tmp/claude-small` (stages in `stage/`, objects in `olean/`).
