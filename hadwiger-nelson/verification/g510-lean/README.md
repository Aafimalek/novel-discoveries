# G510 calibration and Lean replay

The pinned Heule graph has chromatic number **five** by exact independent replay. All **129,795** unordered point pairs were tested and exactly **2,504** are at unit distance. The 510 vertices are pairwise distinct. The supplied five-colouring passes a solver-free check on every pair. The ordered four-colour DIMACS file matches the archived refutation input byte for byte. Two independent checkers accepted the refutation. Lean checks both the finite chromatic number and the transfer of the four-colour obstruction to the real plane. [Plane theorem receipt](g510-light-plane.log)

The [verification note](verification-note.md) states the finite result, gives
the argument linking the data to the chromatic conclusion, and lists the
kernel-checked plane conclusion. A fresh standard-library Python replay
checked every positive LRAT hint through the empty clause. [Replay receipt](preprint-offline-replay.log)

The coordinates are in the eight-element rational basis given by the products of distinct radicals from $\sqrt{3},\sqrt{5},\sqrt{11}$. These products are linearly independent because the three prime square classes are independent in the rational square-class group. Use integer coefficients over the common denominator 96. For each pair, first test the rational coefficient of the squared distance. Only 2,555 pairs pass. Test all seven remaining coefficients on these pairs by the exact product rule for the basis. The legacy traversal specifies only the order of the resulting exact edge set in the CNF.

## Status on 2 December 2026

The later sections of this file are a chronological record. Some of
them describe steps as pending that have since passed. The receipts now
show the following results. Each axiom audit lists only the axioms named.

| Step | Receipt | Axiom audit |
|---|---|---|
| All 11 input shards, 51 LRAT bands and `G510KernelTerminal` (`HN.G510.coreUnsat`, empty clause 80,607 after 41,633 additions) | [kernel-through80607.log](kernel-through80607.log) | `propext`, `Classical.choice`, `Quot.sound` |
| Raw bridge bands `G510RawBand02`–`G510RawBand30` | [raw-bridge-complete.log](raw-bridge-complete.log) | `propext`, `Quot.sound` |
| Bands 00, 01 and 31 | [band00](raw-bridge-band00-checked.log), [band01](raw-bridge-band01-checked.log), [band31](raw-bridge-band31-checked.log) | as recorded in each receipt |
| `HN.G510.RawBridge.core_subsumed` (all 10,529 ordered clauses) | [raw-bridge-complete.log](raw-bridge-complete.log) | `propext`, `Classical.choice`, `Quot.sound` |
| Conditional theorem `HN.G510.no_four_colouring_of_coreUnsat` | [raw-bridge-complete.log](raw-bridge-complete.log) | `propext`, `Classical.choice`, `Quot.sound` |
| Finite theorem `HN.G510.no_four_colouring_via_raw` | [finite-lower-strict.log](finite-lower-strict.log) | `propext`, `Classical.choice`, `Quot.sound` |
| Packed five-colour witness `HN.G510.fiveColour_is_proper` (3.49 s) | [chromatic-five-strict.log](chromatic-five-strict.log) | `propext`, `Quot.sound` |
| `HN.G510.chromatic_five_witness` (chromatic number five) | [chromatic-five-strict.log](chromatic-five-strict.log) | `propext`, `Classical.choice`, `Quot.sound` |
| Plane theorem `HN.G510.unit_distance_plane_requires_five` | [g510-light-plane.log](g510-light-plane.log) | `propext`, `Classical.choice`, `Quot.sound` |

The array-based witness `G510FiveColour` did not pass. It reached the
150-second limit with exit 124. The receipt is
[five-colour-strict-attempt.log](five-colour-strict-attempt.log). The
packed witness replaced it.

### The `memory_exception` lines in `kernel-through80607.log`

`kernel-through80607.log` ends with these lines.

```text
libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)
Command terminated by signal 6
elapsed_s=1.01 peak_rss_kib=2635560 exit=0
```

These lines do not come from the LRAT replay. The log is an excerpt
of one serial run on the build host. The full transcript of that run,
`/var/tmp/codex-hadwiger/g510-sequenced-after-set.log`, is archived here as
[g510-sequenced-after-set.log.txt](g510-sequenced-after-set.log.txt)
(SHA-256 `73a6bc134bba34eda41498a0cf7607567c5fcae41cd830c9c6e38b62686a5747`, byte-identical to the host file).
That run first finished the LRAT replay. The run then
started `replay_raw_final.sh`, which printed `Raw bridge receipts: 35/35.`
and `LRAT proof receipts: 65/65.` and built the real-metric modules. Its
last step, `G510RawFinal`, exceeded the `-M2450` interpreter limit and
aborted. Before that, the replay journal had recorded the terminal band.
The `command` field is omitted below.

```text
{"module":"G510KernelTerminal","kind":"band","last_id":80607,"additions":41633,"hints":10762,"audit":"HN.G510.coreUnsat","log":"G510KernelTerminal-1796132634936789925.log","exit":0,"elapsed_seconds":2.88,"olean_sha256":"d497a8ef2af51c6dff823cb5d9b54477222fde8db4493e21269cfe065b07bffe"}
'HN.G510.coreUnsat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Two different exit fields appear in these logs.

- `replay_g510.py` writes the `"exit"` field in each journal row. It is
  the Python `subprocess` return code of that Lean process. A process
  killed by a signal gets a negative code, for example -6 for SIGABRT.
  All 65 journal rows record 0. `replay_raw_final.sh` accepts a row only
  if the object's SHA-256 still matches the row.
- `/usr/bin/time -f '... exit=%x'` writes the `exit=` field. When a
  signal kills the process, GNU time prints `Command terminated by
  signal N` and reports `%x` as 0. Its own exit status is 128+N, which
  is 134 for SIGABRT. Under `set -euo pipefail` the runners stop on that
  status. The aborted module leaves no `.olean` and no `.checked`
  receipt.

The plane composition passed in a separate fresh overlay with a peak
resident set of 2,383,856 KiB. A later fresh overlay aborted in the same
way, with a peak of 2,510,264 KiB. Both runs are recorded in
`g510-light-plane.log`.

### Memory limit

The successful composition used 95% of the 2,450 MiB (2,508,800 KiB)
cap. The aborted attempts peaked between 2,510,264 and 2,635,560 KiB.
To repeat `G510RawFinal`, use `-M4096` (4,194,304 KiB). That limit is
about 1.76 times the successful peak. The memory gate in `g510_memory.py`
waits only for 2,500,000 KB of free host memory. Before the build, also
check that at least 4,500,000 KB is free. No run has used `-M4096` yet,
and the archived receipts all record `-M2450`. Because
`replay_raw_final.sh` hard-codes `-M2450`, run the final module directly
in the overlay after the script has built the four earlier modules.

```sh
python3 -u "$REPLAY/g510_memory.py"
cd "$OVERLAY"
LEAN_PATH="$OVERLAY:$BRIDGE:$FORMULA_BUILD:$LEAN_PATH" \
  /usr/bin/time -f 'elapsed_s=%e peak_rss_kib=%M exit=%x' timeout 150 nice -n 10 \
  "$LEAN_BIN" -j1 -M4096 -DwarningAsError=true -R "$OVERLAY" \
  -o G510RawFinal.olean G510RawFinal.lean
echo "status=$?"
```

Judge success by `status=0` and the presence of `G510RawFinal.olean`,
not by the `exit=` field.

## Generated modules

The repository does not contain the generated Lean modules. Each
command below writes them into a new directory, and none of them runs
Lean. Run all of them from this directory, with `INPUTS` holding the
pinned inputs from [Reproduce](#reproduce).

| Modules | Command |
|---|---|
| `FastRupDriver.lean` (copied), `G510ProofCore.lean`, `G510Inputs00001.lean` … `G510Inputs10241.lean` (11 shards), `G510KernelBand001.lean` … `G510KernelBand051.lean`, `G510KernelTerminal.lean`, their `.seeds.lrat` and `.steps.lrat` files, `core.cnf`, `manifest.json` | `python3 replay_g510.py 510 "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" --lean "$LEAN_BIN" --hints 45000 --cache-size 1024 --stage-only --offline-linux-stage` |
| `G510Points.lean`, `G510Edges00.lean` … `G510Edges10.lean`, `G510Edges.lean`, `core.cnf` | `python3 gen_lean_510.py "$INPUTS/510.vtx" "$INPUTS/510.edge" "$FORMULA_BUILD"` |
| `G510RawBase.lean`, `G510RawBand00.lean` … `G510RawBand31.lean`, `G510RawBridge.lean`, `build-order.txt`, `source.sha256` | `python3 -B stage_g510_raw_bridge.py "$INPUTS/g510-4.cnf" "$BRIDGE"` |
| `G510FiveColourPacked.lean` | `python3 -B stage_g510_five_colours.py g510-colours5.json "$FORMULA_BUILD" "$WITNESS_BUILD/G510FiveColourPacked.lean" --packed` |

`stage-linux.sh` runs the first two commands in that order, copies the
committed sources, and writes `geometry.sha256`.

```sh
bash stage-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat" \
  "$INPUTS/510.vtx" "$INPUTS/510.edge" "$FORMULA_BUILD"
```

`replay_g510.py` requires a directory that does not exist yet.
`stage_g510_raw_bridge.py` does too. `stage_g510_five_colours.py` reads
the `G510Edges??.lean` shards in `$FORMULA_BUILD`, so run it after
staging. `replay_raw_bridge.sh` copies the committed
`G510GraphBridge.lean` into `$BRIDGE`.

On 2 December 2026 these commands ran into fresh directories with the
pinned inputs. The new `manifest.json` has SHA-256
`2f4abd67e96927410b82a7ca8efcdd61af28e8c7dc3e556bb94ce622b3e00d4d`,
the same as in `kernel-through80607.log`. All 170 recorded source hashes
and 65 build units match. The bridge `source.sha256` matches the checked
bridge build. `G510FiveColourPacked.lean` has SHA-256
`552bd2266fa6cf25268eef6fe265d5391e881e01a7f7bc18477a8e19c82e632c`, as in
`chromatic-five-strict.log`.

## Reproduce

Use Python 3.14.4 or another compatible Python 3. From this directory, set `INPUTS` and `STAGE` to scratch directories. Download the two inputs from the pinned upstream commit with `curl`.

```sh
upstream=https://raw.githubusercontent.com/marijnheule/CNP-SAT/bb414955a6ef5f49f7df2b245b1e778aa67c068a
curl --fail --location "$upstream/vtx/510.vtx" -o "$INPUTS/510.vtx"
curl --fail --location "$upstream/edge/510.edge" -o "$INPUTS/510.edge"
python3 exact_g510.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --cnf "$INPUTS/g510-4.cnf"
python3 gen_lean_510.py "$INPUTS/510.vtx" "$INPUTS/510.edge" "$STAGE"
cmp "$INPUTS/g510-4.cnf" "$STAGE/core.cnf"
python3 colour_five.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --colours g510-colours5.json
```

`exact-geometry.log` records both input SHA-256 hashes and the hashes of the generated Lean files and DIMACS formula. The previous independent checks of the compressed four-colour refutation are recorded in [calibration.log](../six-chromatic-search/calibration-510/calibration.log).

## Recheck the colouring bounds

The five-colour witness gives class sizes 113, 107, 109, 95, and 86. The four-colour formula uses one Boolean variable per vertex and colour, requires a colour at every vertex, and forbids equal colours across each of the 2,504 edges. Fixing triangle $(0,3,4)$ to three distinct colours preserves colourability by permuting the colour names. Choosing any true colour per vertex gives a proper colouring from a satisfying assignment.

```sh
python3 colour_five.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --cnf "$INPUTS/g510-5.cnf"
timeout 65 nice -n 10 kissat "$INPUTS/g510-5.cnf" > "$INPUTS/g510-5-model.log"
# Kissat exit 10 supplies a satisfying assignment.
python3 colour_five.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --model "$INPUTS/g510-5-model.log"
xz -dc ../six-chromatic-search/calibration-510/g510-4.drat.xz > "$INPUTS/g510-4.drat"
drat-trim "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.drat" -L "$INPUTS/g510-4.lrat"
lrat-check "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat"
```

Use Kissat 4.0.4 revision `8af8e56f174b778aef3aa45af9f739b2a5f492c2` and `drat-trim` / `lrat-check` at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. The LRAT matches its original SHA-256 `183e86129ff6f2d90fb772b7afadd0d1341f95f1a482867129509b2af6cf20b1`. The replay logs record commands, hashes, and the independent checker verdicts. No geometric six-chromatic witness follows from this calibration.

## Strict Linux Lean replay on the Windows host

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the pinned Mathlib build at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on `LEAN_PATH`, and a fresh working directory. Staging checks the pinned CNF and LRAT, reconstructs the geometry files, and prepares 65 serial proof build units without starting Lean. Every build module checks the Windows host's free physical memory and waits 60 seconds below 2,500,000 KB. Compilations use one Lean worker, a 2,450 MB memory limit, a 240-second wall limit, and warnings as errors. A stage lock prevents overlapping launches into the same directory.

```sh
bash stage-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat" \
  "$INPUTS/510.vtx" "$INPUTS/510.edge" "$BUILD"
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$BUILD" geometry
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$BUILD" proof 1
# Increase 1 to the next intended cumulative band limit as receipts pass.
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$BUILD" final
```

The geometry command can take explicit module names after `geometry`. The final phase requires a matching terminal kernel-object receipt and audits the exact CNF bridge, the four-colouring exclusion, and the plane lower bound. `strict-stage.log` records the offline stage and gate check. This stage contains sources, with build results recorded separately as they pass.

The generic CNF semantics module now builds with warnings as errors in the staged Linux toolchain. The exact theorems `HN.ColourCNF.colourFmla_sat` and `HN.ColourCNF.no_colouring_of_refutation` audit to `propext` and `Quot.sound`. An initial dependent elimination in the proof of edge-clause membership failed. Taking `List.mem_map.mp` and `List.mem_range.mp` explicitly fixed the proof. See `colourcnf-strict.log` for the replay. The raw bridge later bound this module to the full G510 instance. See [Status](#status-on-2-december-2026).

The geometry data now import `TowerArithmetic`, which uses only core rational arithmetic. The older `AlgebraicWitness` import path exceeded the fixed Lean memory cap. This split allows exact finite arithmetic to build before the imports for real-plane soundness. The 510-point list and block `G510Edges00` of 250 listed pairs passed a warnings-as-errors build. `HN.G510.ptsList_length` and `HN.G510.edges00_unit` audit to `propext`, `Classical.choice`, and `Quot.sound`. The strict replay uses `geometry TowerArithmetic G510Points G510Edges00 G510AuditFirstGeometry`. See `geometry-strict-prefix.log` for the original failure, the clean checks and their hashes.

Blocks `G510Edges01` through `G510Edges04` also compiled with warnings as errors, bringing the strict build checkpoint to 1,250 exact unit tests. Their source and object receipts are in `geometry-through04.log`. The explicit theorem audit at this checkpoint covers the point-list length and block `G510Edges00`. The aggregate audit, recorded below, came later.

`G510Edges05` then passed the same strict build, extending the checked compilation to 1,500 edge tests. The gate paused again before `G510Edges06`. The exact source, object receipt and memory readings are in `geometry-through05.log`.

The current strict compilation covers **2,000 of 2,504** listed unit tests through `G510Edges07`. `geometry-later-shards.log` records these receipts. The aggregate theorem audit came later and is recorded below.

All eleven arithmetic shards and their aggregate have now compiled with
warnings as errors. The audited Lean theorems have reached the exact list
of 510 points and the ordered list of 2,504 edges. Theorem
`HN.G510.edges_unit` proves the squared-distance identity for every
listed edge in the rational tower. `ptsList_length` and `edges_unit`
use `propext`, `Classical.choice`, and `Quot.sound`, and `edges_length`
uses only `propext`. The strict commands and exact source and object
hashes are in `geometry-aggregate-audit.log`. The Euclidean interpretation,
exact CNF identity, and terminal LRAT replay are separate obligations.

The split real-arithmetic module `RealTowerSoundness.lean` passed a
strict build. `PlaneColouring.real_sq_dist_of_towerUnitTest` converts
any successful rational tower unit test into the real squared-distance
identity of the evaluated point coordinates. Its assumptions are
nonnegative radicands and the checked Boolean unit-test equality.
The axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`.
The replay pins the imported `TowerArithmetic` object in
`real-tower-audit.log`.

Comparing the full solver CNF in one Lean goal exceeded the memory
limit with `decide +kernel` and then hit the wall limit with `rfl`.
Both runs are recorded in `whole-formula-attempts.log`.

The concrete theorem `HN.G510.real_edges_unit` also passed the strict
one-worker build. For each pair in the pinned edge list, the real
coordinates obtained by evaluating the rational tower at the square
roots of 3, 5, and 11 have squared Euclidean distance one. The audit
reports `propext`, `Classical.choice`, and `Quot.sound`.
The [replay receipt](real-edges-audit.log) pins both dependency objects.

After checking the aggregate geometry and compiling `RealTowerSoundness`,
put `G510RealEdges.lean` in the fresh real-arithmetic overlay and run the
following with the overlay, aggregate build, and pinned Mathlib on
`LEAN_PATH`.

```sh
python3 "$REPLAY/g510_memory.py"
timeout 115 nice -n 10 "$LEAN_BIN" -j1 -M2450 -DwarningAsError=true \
  -R "$OVERLAY" -o "$OVERLAY/G510RealEdges.olean" "$OVERLAY/G510RealEdges.lean"
```

## Clause-by-clause solver bridge

The offline staging script accepts the pinned 10,529-clause DIMACS
input and checks its vertex clauses, the four ordered clauses for
each edge and the three symmetry-breaking clauses. It produces 32
small coverage bands on the exact formula declarations emitted by
`FastRupDriver.lean`. Each generated proof has one constructive
membership argument per CNF clause. The intended Lean conclusion,
`HN.G510.RawBridge.core_subsumed`, says every clause in the actual
solver input belongs to the colour formula.

```sh
python3 -B stage_g510_raw_bridge.py "$INPUTS/g510-4.cnf" "$BRIDGE"
bash replay_raw_bridge.sh "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE" G510RawBase G510RawBand00
```

`FORMULA_BUILD` contains the checked `G510Edges`, `ColourCNF`, and
`G510ProofCore` objects. Set `LEAN_PATH` to the pinned Mathlib build,
as for the strict Linux replay above. Omitting the optional module
names starts the serial aggregate build and the conditional graph
theorem. The runner pins the exact dependency objects and checks
memory before each Lean invocation.

Independent regeneration matched the staged module hashes. Changing
one literal in the DIMACS input was rejected before staging.
The first strict base build flagged two unused simp arguments, which
are corrected in this source. The stage and first build receipts
record those distinct outcomes. The corrected bands and the conditional
theorem later passed strict compilation, as recorded in
[raw-bridge-complete.log](raw-bridge-complete.log).

The corrected `G510RawBase` compiled with warnings as errors in
14.00 seconds after the Windows memory gate opened at 2,502,148 KB.
Lean audited `HN.G510.triangle` to `propext`,
`Classical.choice`, and `Quot.sound`, and the generic edge-clause
membership theorem to `propext` and `Quot.sound`.
The [base receipt](raw-bridge-base-checked.log) pins the source,
object, imported objects, and command.

An independent parser checks every staged Lean leaf against the
ordered solver clauses. It also reads the geometry shard sources
for exact lookup indices and verifies their full edge set against
the pinned upstream edge file. It rejected the old final band
because its second fixed-colour clause repeated the first. The
patched generator emits all three separately. The parser verified
all 10,529 rows in 32 balanced bands after the patch.

```sh
python3 -B stage_g510_raw_bridge.py "$INPUTS/g510-4.cnf" "$BRIDGE"
python3 -B audit_g510_raw_bridge.py "$INPUTS/g510-4.cnf" "$INPUTS/510.edge" \
  "$FORMULA_BUILD" "$BRIDGE"
```

The [input audit receipt](raw-bridge-input-audit.log) pins all
eleven lookup shard sources and the exact regenerated stage.
The Lean clause-band and terminal refutation audits later passed. See
[raw-bridge-complete.log](raw-bridge-complete.log) and
[kernel-through80607.log](kernel-through80607.log).

The first strict run of `G510RawBand00` stopped at name elaboration.
Lean interpreted the synthesized numeric-suffix internal declaration
reference as a hygienic identifier and could not resolve it.
The new stage builds the exact `Name.num` chain in a term elaborator,
checks that the declaration exists in the imported environment,
and returns that constant directly. The offline input audit again
accepted all 10,529 rows. The next fresh strict run is gated on
host memory. The [receipt](raw-bridge-direct-name-stage.log) records
the rejected build and the restaged source hashes.

## G510 five-colour witness for Lean

The witness table and eleven exact edge-block checks can now be staged
from the pinned five-colour assignment. The verifier independently
checked 510 colour entries and all 2,504 staged geometry edges, with
class sizes 113, 107, 109, 95, and 86. A monochromatic-edge control was
rejected. Two generated Lean sources matched byte for byte.

```sh
python3 -B stage_g510_five_colours.py g510-colours5.json "$FORMULA_BUILD" "$OVERLAY/G510FiveColour.lean"
python3 -B g510_memory.py
LEAN_PATH="$FORMULA_BUILD:$LEAN_PATH" timeout 150 nice -n 10 "$LEAN_BIN" \
  -j1 -M2450 -DwarningAsError=true -R "$OVERLAY" -o "$OVERLAY/G510FiveColour.olean" \
  "$OVERLAY/G510FiveColour.lean"
```

The [receipt](five-colour-lean-stage.log) pins the assignment, all
geometry shard sources and the generated module. This array-based
module reached the 150-second limit in its strict build
([five-colour-strict-attempt.log](five-colour-strict-attempt.log)).
The packed module `G510FiveColourPacked`, generated with `--packed`,
passed in 3.49 seconds. `HN.G510.fiveColour_is_proper` audits to
`propext` and `Quot.sound`, and `HN.G510.chromatic_five_witness` to
`propext`, `Classical.choice` and `Quot.sound`
([chromatic-five-strict.log](chromatic-five-strict.log)).

Direct name lookup passed a fresh strict build of `G510RawBase`
and `G510RawBand00`. The theorem
`HN.G510.RawBridge.bridge00` establishes clause coverage for
the first 329 ordered clauses of the imported solver formula.
Its axiom audit reports only `propext` and `Quot.sound`.
The [strict receipt](raw-bridge-band00-checked.log) pins the
verified objects and dependencies.

The strict build of `G510RawBand01` also passed. It covers
rows 330–658 of the ordered DIMACS, including the first
148 edge clauses. The theorem's axiom audit is
`propext` and `Quot.sound`. Together the first two bands
cover 658 rows. The [receipt](raw-bridge-band01-checked.log)
pins the checked base and mixed vertex/edge proof.

The final band also passed strict Lean checks on ordered rows
10200–10529, including all three fixed-colour clauses.
Its audit reports propext, Classical.choice, and Quot.sound.
The [receipt](raw-bridge-band31-checked.log) binds the corrected
source and compiled object. The middle bands 02–30 and the aggregate
theorem `HN.G510.RawBridge.core_subsumed` later passed. Each middle
band audits to `propext` and `Quot.sound`, and the aggregate audits to
`propext`, `Classical.choice` and `Quot.sound`
([raw-bridge-complete.log](raw-bridge-complete.log)).

The [independent symmetry audit](raw-bridge-symmetry-audit.log) also
checked that the three fixed DIMACS rows set colours 0, 1, and 2 on
vertices 0, 3, and 4 respectively. Those vertices form a triangle in
the pinned edge set. For each of its 24 proper four-colour assignments,
the audit found exactly one permutation that puts those three colours
in the required order. Removing one triangle edge was rejected.
This is a computation supporting the conditional graph bridge. The
Lean bridge `HN.G510.no_four_colouring_of_coreUnsat` later passed
its strict build ([raw-bridge-complete.log](raw-bridge-complete.log)).

## Raw terminal composition

The [verification note](verification-note.md#reproduction) gives the
serial commands from the next graph-bridge check to the final plane
theorem. `replay_raw_final.sh --plan` checks the existing raw bridge and
LRAT receipts without launching Lean. The final runner requires both
complete replays and builds the real metric and terminal composition in
a separate overlay. The strict composition and all printed axiom audits passed on the recorded run.
Other fresh runs hit the memory cap. See
[Memory limit](#memory-limit).
The [preflight receipt](raw-final-preflight.log) records the current
prefix, the staged source hashes and the rejected mixed-tool input.
