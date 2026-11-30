# Sizes 14, 15 and 16 in Lean

Goal: every linear saturated `Design 6` (maximal partial arrangement of Euler's 36 officers)
has at least 17 words. Together with the size-17 work this gives the minimum 18.

## Status

| Size | Theorem | State |
|---|---|---|
| 14 | `LatinGap.Small.card_ne_14`, `fifteen_le` (`SmallCard14`) | Kernel-checked, one environment |
| 15 | `LatinGap.Small.card_ne_15`, `sixteen_le` (`SmallCard15`) | Kernel-checked, one environment |
| 16 | `card_ne_16`, `seventeen_le` (`SmallCard16.lean`, not built) | Open: see "Size 16" |

Every built theorem prints only `propext`, `Classical.choice`, `Quot.sound`. Build logs with
source SHA-256 hashes are in `logs/` and `cases/*/`.

Sizes 14 and 15 also build on the flattened size-17 base (`join17.sh`,
`logs/wsl-join17-s14-s15.log`): `LatinGap` is the shim `LatinGapShim.lean`
(`import C14GeometryDeps06`), whose object is byte-identical to
`/var/tmp/claude-c17/structure/LatinGap.olean`; the kernel-band objects are reused because
`FastRupDriver.olean` is byte-identical to the size-17 one.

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

All clause families and normalizations are kernel-checked. Every formula below is UNSAT
with an `lrat-check`-verified pure RUP proof (`/var/tmp/claude-small/<case>/`,
`c16/proofs.log`); hints = total RUP hints of the trimmed proof.

| m | Case (cube) | Formula | Hints | Lean |
|---|---|---|---|---|
| 2 | group-0 profile (4) | plain | 3.1M | **K(sep)** `S16M2P4.valid` (`cases/s16m2p4`) |
| 2 | (3,1) | anchor-sym | 7.8M | **K(sep)** `S16M2SP31.valid` (`cases/s16m2sp31`) |
| 2 | (2,2) | min-highs, CaDiCaL | 11.2M | chain started, stopped |
| 2 | (2,1,1), f(1,0) = 2 / ≥ 3 | min-highs, CaDiCaL | 23.8M + 3.4M | – |
| 2 | (1,1,1,1), (f(1,0),f(1,1)) = (2,2)/(2,3)/(3,3) | min-highs, CaDiCaL | 42.3M + 29.4M + 4.9M | x33 chain started, stopped |
| 2 | cover (anchor-sym base + 5 lemmas) | | 12k | – |
| 1 | f(3,0) ≥ 2 | coord-sort + t5 + matching | 1.2M | – |
| 1 | isolated anchor word (f(g,0) = 1): 5 cubes | same | solved (default kissat ≤ 18 min); proofs not made | – |

**Blocker: composition memory.** A kernel band object costs about 370 bytes per RUP hint
(`S16M2SP31` bands: 2.9 GB for 7.8M hints), and importing a chain reads it in full
(importing the two finished chains: 4.7 GB resident). The size-16 cases total about 130M
hints, i.e. roughly 48 GB of objects, while compositions are limited to `-M11000` and the
final ≥ 18 theorem must also import the size-17 chains. Size 16 therefore needs proofs about
15× smaller (stronger Lean-provable clauses or normalizations, e.g. the archive's
`order16/` profile and wedge cases), not more replay time. `SmallRupDriver` (shared
subterms) gives byte-identical object sizes, so it does not help; larger bands do not
change the kernel time (≈ 25 min per million hints).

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
