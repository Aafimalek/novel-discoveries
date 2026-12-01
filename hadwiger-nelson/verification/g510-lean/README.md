# G510 calibration and Lean replay

The pinned Heule graph has chromatic number **five** by exact independent replay. All **129,795** unordered point pairs were tested and exactly **2,504** are at unit distance. The 510 vertices are pairwise distinct. The supplied five-colouring passes a solver-free check on every pair. The ordered four-colour DIMACS file matches the archived refutation input byte for byte. Two independent checkers accepted the refutation. Lean checks both the finite chromatic number and the transfer of the four-colour obstruction to the real plane. [Plane theorem receipt](g510-light-plane.log)

The [verification note](verification-note.md) states the finite result, gives
the argument linking the data to the chromatic conclusion, and lists the
kernel-checked plane conclusion. A fresh standard-library Python replay
checked every positive LRAT hint through the empty clause. [Replay receipt](preprint-offline-replay.log)

The coordinates are in the eight-element rational basis given by the products of distinct radicals from $\sqrt{3},\sqrt{5},\sqrt{11}$. These products are linearly independent because the three prime square classes are independent in the rational square-class group. Use integer coefficients over the common denominator 96. For each pair, first test the rational coefficient of the squared distance. Only 2,555 pairs pass. Test all seven remaining coefficients on these pairs by the exact product rule for the basis. The legacy traversal specifies only the order of the resulting exact edge set in the CNF.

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

The generic CNF semantics module now builds with warnings as errors in the staged Linux toolchain. The exact theorems `HN.ColourCNF.colourFmla_sat` and `HN.ColourCNF.no_colouring_of_refutation` audit to `propext` and `Quot.sound`. An initial dependent elimination in the proof of edge-clause membership failed. Taking `List.mem_map.mp` and `List.mem_range.mp` explicitly fixed the proof. See `colourcnf-strict.log` for the replay. Binding this module to the full G510 instance remains a separate step.

The geometry data now import `TowerArithmetic`, which uses only core rational arithmetic. The older `AlgebraicWitness` import path exceeded the fixed Lean memory cap. This split allows exact finite arithmetic to build before the imports for real-plane soundness. The 510-point list and block `G510Edges00` of 250 listed pairs passed a warnings-as-errors build. `HN.G510.ptsList_length` and `HN.G510.edges00_unit` audit to `propext`, `Classical.choice`, and `Quot.sound`. The strict replay uses `geometry TowerArithmetic G510Points G510Edges00 G510AuditFirstGeometry`. See `geometry-strict-prefix.log` for the original failure, the clean checks and their hashes.

Blocks `G510Edges01` through `G510Edges04` also compiled with warnings as errors, bringing the strict build checkpoint to 1,250 exact unit tests. Their source and object receipts are in `geometry-through04.log`. The explicit theorem audit at this checkpoint covers the point-list length and block `G510Edges00`. The aggregate audit awaits the remaining six blocks.

`G510Edges05` then passed the same strict build, extending the checked compilation to 1,500 edge tests. The gate paused again before `G510Edges06`. The exact source, object receipt and memory readings are in `geometry-through05.log`.

The current strict compilation covers **2,000 of 2,504** listed unit tests through `G510Edges07`. `geometry-later-shards.log` records the latest receipts. The aggregate theorem audit is still pending.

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
are corrected in this source. Strict compilation of the corrected
bands and the conditional theorem remains pending. The stage and
first build receipts record those distinct outcomes.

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
The Lean clause-band and terminal refutation audits remain pending.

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

Run this after the higher-priority clause-bridge replay reaches a
checkpoint. The [receipt](five-colour-lean-stage.log) pins the assignment,
all geometry shard sources and the generated module. Its Lean build
and axiom audit are still pending.

Direct name lookup passed a fresh strict build of `G510RawBase`
and `G510RawBand00`. The theorem
`HN.G510.RawBridge.bridge00` establishes clause coverage for
the first 329 ordered clauses of the imported solver formula.
Its axiom audit reports only `propext` and `Quot.sound`.
The [strict receipt](raw-bridge-band00-checked.log) pins the
verified objects and dependencies. The next band covers mixed
vertex and edge clauses and is waiting at the shared memory gate.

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
source and compiled object. Coverage of the middle bands and
the aggregate theorem remains pending.

The [independent symmetry audit](raw-bridge-symmetry-audit.log) also
checked that the three fixed DIMACS rows set colours 0, 1, and 2 on
vertices 0, 3, and 4 respectively. Those vertices form a triangle in
the pinned edge set. For each of its 24 proper four-colour assignments,
the audit found exactly one permutation that puts those three colours
in the required order. Removing one triangle edge was rejected.
This is a computation supporting the conditional graph bridge. Its
strict Lean replay is waiting for the host memory gate.

## Raw terminal composition

The [verification note](verification-note.md#reproduction) gives the
serial commands from the next graph-bridge check to the final plane
theorem. `replay_raw_final.sh --plan` checks the existing raw bridge and
LRAT receipts without launching Lean. The final runner requires both
complete replays and builds the real metric and terminal composition in
a separate overlay. The strict composition and all printed axiom audits passed on the recorded run.
The [preflight receipt](raw-final-preflight.log) records the current
prefix, the staged source hashes and the rejected mixed-tool input.
