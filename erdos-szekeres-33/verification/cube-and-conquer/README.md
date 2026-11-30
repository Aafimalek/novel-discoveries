# Cube-and-conquer for the eight surviving quartet cubes

Target: the canonical anchored residual `anchor-7-32.cnf` (37,365 variables,
474,144 clauses, SHA-256
`7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95`), regenerated
here from the pinned Baek–Balko upstream with the hash-checked
`../endpoint-benchmark/fetch_upstream.sh` and `../anchor-benchmark/generate.py`.
The [quartet split](../anchor-benchmark/lean-external-input/packet-split/README.md)
leaves eight cubes on variables `245, 255, 420, 3585` open:
`0000, 0001, 0011, 0111, 1000, 1100, 1110, 1111`.

**Status: 0 of 8 surviving cubes closed.** Nothing here proves or refutes the
33-point case. The material below is tooling plus measured hardness.
Since the [Lean reflection theorem](../anchor-benchmark/lean-external-input/packet-split/README.md#reflection-five-cubes-suffice),
only the five cubes `0000, 0001, 0011, 0111, 1111` need certificates. The mirror
cubes `1000, 1100, 1110` follow from them. `decode_vars.py` names DIMACS variables
by regenerating the upstream dictionary; for example, 245, 255, 420, and 3585 are
`v(0,10,21)`, `v(0,10,31)`, `v(0,21,31)`, and `v(10,21,31)`.

## Exhaustiveness without new Lean trust

Rather than extending the Lean cube checker for every new split, the
cube proofs are merged into **one LRAT refutation of the unchanged parent**.
`compose_lrat.py` takes leaves of a complete binary decision tree. Each
leaf is either refuted by an LRAT for `parent + unit rows of the cube` or by
unit propagation from the parent (for example the eight packet-forbidden
quartet cubes). For each leaf cube `c`, every lemma `C` becomes `C ∨ ¬c`.
Its RUP hints are recomputed by propagation, so references to the appended
unit rows disappear. Inner nodes are joined by two-hint RUP steps, ending in
the empty clause. The tool checks that the cubes are exactly the leaves of a
complete tree; a missing leaf or a proof for a different cube is rejected.
The output still needs an independent checker. Once every leaf is closed, the
composed file is an ordinary LRAT for the exact parent. It would be checked by
`lrat-check` and by the Lean frontend's existing theorem
`ES33.ExternalInput.es33_of_parsed_target32_lrat`, with no new Lean statement
and no separate exhaustiveness proof.

Kissat 4's bounded variable addition (`factor`) adds clauses over fresh
extension variables with empty hint lists. These clauses are RAT steps that the lifting
does not support, so `conquer.sh` runs Kissat with `--factor=false` and the
composer rejects RAT steps, steps without hints, and variables beyond the header.
The first control attempt, with default Kissat options, failed on exactly such a
step (`1161 285 53 0 0` over the 284-variable control), which is how this was found.

| Script | Role |
|---|---|
| `append_units.py` | parent rows byte-for-byte, then one unit row per cube literal |
| `complete_tree.py` | march_cu cubes → all leaves of the complete decision tree, including leaves that look-ahead refuted and omitted |
| `conquer.sh` | per leaf: bounded Kissat, DRAT-trim → LRAT, separate `lrat-check`; resumable JSONL with hashes |
| `make_tree.py` | checked leaves (plus optional RUP leaves) → composer input; fails naming any open leaf |
| `compose_lrat.py` | single parent LRAT as described above |
| `probe.sh`, `deepen.sh` | bounded diagnostic probes; no proofs kept |

### Five-label packet split

[The pentad replay](PENTAD.md) checks five shallow exhaustive trees.
There are 74 packet-RUP leaves and 40 open leaves across the five
canonical roots.

### Control

[`control-5-8.log`](control-5-8.log): the anchored pentagon control
`anchor-5-8.cnf` (SHA-256 `5bcd109d…1c551c71`) split into a five-leaf tree on
variables 1–4. All five leaves were refuted, DRAT-trim verified and `lrat-check`
verified. The composed parent LRAT (SHA-256
`8a18b07ab82bf51670782ad0627242eb0bf263ed20cae7f9d7015ab491e3999b`) gave
`c VERIFIED`. Dropping a leaf was rejected (`missing subtree`). In earlier
ad-hoc checks, mismatching a leaf's proof and cube and flipping one literal of
the composed file were both rejected.

## Hardness measurements on cube 0011 (diagnostic only)

Tools: Kissat 4.0.4 at `8af8e56f`, binary SHA-256 `7af92281…5e04bfa`;
march_cu from `marijnheule/CnC` at `705b60c6`, built with `-std=gnu99 -fcommon`,
binary SHA-256 `a8b7dfdf…6505092`. The machine was shared and oversubscribed
(load average ≈ 11 on 8 cores), so wall times are pessimistic.

- `c0011.cnf` = parent + units `-245 -255 420 3585`, SHA-256
  `537785df9877a38713be6f0771307b5b8314b6ce69db54daead03cad73e54102`.
- march_cu `-d 8`: 256 cubes and **0 refuted leaves** in 76 s.
  It found 84 failed-literal units. The cube file has SHA-256 `ac4232d7…54fc03fe`.
  Kissat `--unsat` timed out (exit 124) at 120 s on cubes 1, 100 and 200.
- One look-ahead path (`deepen.sh`, 8 more decisions per level, first cube each
  time): level 1 (12 fixed literals) and level 2 (20 fixed literals) both gave
  256 cubes with 0 refuted leaves, and the Kissat probe timed out at 60 s each time.
  Further levels are recorded in [`deepen-c0011.tsv`](deepen-c0011.tsv) as they
  finish.

Interpretation, deliberately limited: at depth 20 below the root there is still
no look-ahead refutation on this path and no 60-second Kissat refutation. A
uniform tree to that depth already has about 10^6 leaves per surviving cube. No
completion estimate is claimed from one path.

## Calibration: complete pipeline on the 16-label hexagon control

[`pipeline.sh`](pipeline.sh) runs the whole method: march_cu cubes → `complete_tree.py`
→ `conquer.sh` (Kissat `--factor=false`, then DRAT-trim → LRAT and a separate `lrat-check`
for every leaf) → `make_tree.py` → `compose_lrat.py` → `lrat-check` of the
single composed LRAT against the unchanged parent. The 16-label anchored
hexagon control `anchor-6-16.cnf` comes from `../anchor-benchmark/generate.py`
(3,338 variables, 22,646 clauses, SHA-256
`0c5589c10dc3df593259d54d18960c0d2b815d61915a991146374fe02fc35b19`). It is the
`k = 6` analogue of the target. Its UNSAT status is the known theorem ES(6)=17, so this
run calibrates the tooling and is not a new result.

`pipeline.sh anchor-6-16.cnf OUT 8 900` gave the following
([log](calibration-6-16/pipeline.log), [per-leaf rows](calibration-6-16/results.jsonl),
[leaves](calibration-6-16/leaves.txt), [march log](calibration-6-16/march.log)):

- march_cu `-d 8`: 245 cubes, including 9 that look-ahead refuted, in 17.9 s.
  `complete_tree.py` found no missing sibling, so the 245 leaves form a complete tree.
- All 245 leaves: Kissat exit 20, DRAT-trim `s VERIFIED`, and `lrat-check` `c VERIFIED`.
- The composed parent LRAT has 1,038,769 lemmas, 385,380,942 bytes and SHA-256
  `5014a703e2284d59e3e4686b5bc915a299344f51727f591a1a71153f0334ed6a`.
  `lrat-check` accepted it against `anchor-6-16.cnf` with **`c VERIFIED`**. The file
  is kept outside git (`/var/tmp/claude-es/cal616/d8/composed.lrat`) and is regenerated by the command above.
- Time, measured on a shared, loaded machine: leaf solving took 903 s of CPU in total.
  The median leaf took 0.5 s, the 90th percentile 6.6 s and the slowest 120.5 s; the ten slowest
  leaves account for 600 s. Proof checking and composition took the rest of the
  3,356 s wall time. In the same session, one monolithic Kissat run on the
  parent took 476 s without proof output.

What the calibration shows: the method is sound end to end at this size. Composition
yields one ordinary LRAT of the parent, so no new Lean exhaustiveness statement is
needed. At depth 8 the split gave no reduction in total solver work (903 s
against 476 s). It only spreads the work over parallel leaves, and the leaf times are
heavy-tailed. Any extrapolation to the target should assume total
work at least comparable to a monolithic solve.
