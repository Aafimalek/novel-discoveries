# Checked raw DIMACS and LRAT frontend for the anchored ES33 target

The Lean frontend reads the actual binary DIMACS input, checks its ordered signed
rows against the internal 32-label formula and passes the accepted rows directly
to the Lean LRAT checker. The target parameters are `(n, K, A, B) = (32, 7, 7, 6)`,
with 37,365 variables and 474,144 clauses.

- `CanonicalDimacs.lean` accepts canonical LF-terminated DIMACS, with a strict
  header, one ASCII space between words, canonical decimal and a terminal zero
  for each clause. It checks declared bounds, row count and EOF. The checked
  chunking theorem equates arbitrary successive chunks with their flattened
  input, including failure.
- `FastNumbering.lean` proves that the hash-map cache implements the exact
  one-based `List.idxOf` numbering, including duplicate or missing keys. It
  uses the existing typed row constructors and preserves order and polarity.
- `TargetInput.lean` proves that successful raw-file parser acceptance fixes
  both header fields and gives ordered signed-row equality with the original
  compiled target. The proof does not refer to an input checksum.
- `Certificate.lean` proves that Lean's LRAT checker refutes the same rows
  as received from the frontend. The adapter preserves clause positions and
  shifts each nonzero DIMACS variable ID down by one for the checker. It
  reindexes gapped LRAT references to the checker's dense learned clause IDs.
- `TargetReduction.lean` proves `ES33.ExternalInput.es33_of_parsed_target32_lrat`.
  Given exact target parse acceptance and a successful LRAT check of that parsed
  document, every `p : Fin 33 ↪ ES33.Plane` satisfying `ES33.GeneralPositionAll p`
  has a seven-element subset of `Finset.univ.map p` in convex position.
  The final theorem's audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

The external solver input was emitted by upstream revision
`61bfbd6f04d73865a5037b0a416d5ba18ce34fbd`, after checking the two upstream
source hashes in `../../endpoint-benchmark/fetch_upstream.sh`. All 8,630,171
input bytes had SHA-256
`7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95`.
Two independent Python comparators accepted its content, and the checked Lean
frontend accepted it when executed. The command's accepted return value is a
runtime observation. `parseTarget32_sound` and `certificate_sound` are kernel
theorems. They and `checkDocumentProof_sound` audit to `propext`,
`Classical.choice`, and `Quot.sound`.

## Replay

From the parent `anchor-benchmark` directory on a Linux checkout:

```sh
(cd ../endpoint-benchmark && bash fetch_upstream.sh)
python3 -B generate.py ../endpoint-benchmark/upstream
python3 -B canonical-stream-binding/stream_binding.py --external anchor-7-32.cnf
python3 -B ../packet-family-serializer/replay_arithmetic_stream.py anchor-7-32.cnf
python3 -B lean-external-input/replay.py --lean /path/to/lean \
  --out /path/to/new-overlay --cnf anchor-7-32.cnf
```

Add `--mathlib-packages /path/to/.lake/packages` to rebuild all 33
archived local dependencies and the final geometry theorem. The runner
checks the pinned project manifest, including Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and uses the compiled
package libraries read-only. The archived sources have SHA-256
`d0404d49bf2831a5cdbf4aa7c7ced46e9d99a377f710ee9b2342ec5c768219fc`.
The clean dependency build and final module ran in successive stages
against those exact packages. The first attempt to invoke the final
module from the dependency root was rejected by Lean's source-root
check. Explicitly setting `--root` to the frontend directory recovered it.

The replay pins Lean 4.36.0 revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and the archived typed-compiler source closure. Run it with Python 3.12 or
later. It builds with one Lean worker,
warnings as errors, a 2250 MB Lean memory cap and 240 seconds per command. The
runtime replay checks the matched file and rejects a validly formatted alteration
of its first literal, with the same header and number of rows. The LRAT smoke
fixture checks that a proof for opposite units is accepted and the same proof
fails for two positive units. Ordinary `decide` was tried on the tiny LRAT
control and got stuck at the checker's internal recursion. The smoke run uses
executable evaluation and the general LRAT soundness proof is kernel-checked.

The pinned 1,000-clause negative pentagon control also yielded a standard
gapped LRAT trace. DRAT-trim and its C LRAT checker independently verified it.
The Lean frontend and checker accepted the same trace after clause-ID remapping.
The checker sources were at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. GCC 15
needed `-std=gnu99` to expose `getc_unlocked` when building DRAT-trim. The
control logs record inputs, tool binaries and exact proof hashes.

```sh
bash lean-external-input/replay_control.sh anchor-5-8.cnf /path/to/kissat \
  /path/to/drat-trim /path/to/lrat-check /path/to/control-replay
LEAN_PATH=/path/to/new-overlay/objects /path/to/lean --run \
  lean-external-input/VerifyControl.lean anchor-5-8.cnf \
  /path/to/control-replay/anchor-5-8.lrat
```

## Bounded certificate search

Kissat 4.0.4 revision `8af8e56f174b778aef3aa45af9f739b2a5f492c2`, built with
`./configure && make -j1` and GCC 15.2.0, parsed this exact input and reached the
180-second time cap. The process exited 124 and left the incomplete trace named
in the log. There was no UNSAT verdict, accepted certificate, satisfiable
orientation assignment or geometric counterexample. The partial trace is kept
in local scratch. Its SHA-256 and size are in [the solver log](logs/kissat-target.log).

```sh
bash lean-external-input/replay_search.sh anchor-7-32.cnf /path/to/kissat /path/to/new.drat
```

With a complete proof, independently replay the original CNF and proof with
DRAT-trim, generate LRAT, and supply that LRAT with `--lrat /path/to/proof.lrat`
to the Lean replay. The original unaugmented input remains unresolved.

A follow-up run used Kissat's satisfiability-focused schedule. It timed out
at 180 seconds with exit 124 and a partial trace. The same requirement
applies to any future satisfiable orientation pattern. It must produce an
exact general-position 33-point coordinate witness and pass a separate
convex-subset check.

```sh
bash lean-external-input/replay_search.sh anchor-7-32.cnf /path/to/kissat \
  /path/to/sat-focused.drat --sat --seed=1
```

The four derived target files add the four sign combinations on DIMACS
variables 1 and 2. An independent byte reread verified all 474,144
original ordered rows in every derived formula. Every parent assignment
satisfies one of the four pairs of extra units, so exclusion of the parent
requires a checked exclusion in all four cubes. The first cube timed out
at 60 seconds. The manifest and both new run receipts record the exact
input and partial proof hashes.

```sh
python3 lean-external-input/stage_cubes.py anchor-7-32.cnf /tmp/es33-cubes
timeout 60 nice -n 10 /path/to/kissat /tmp/es33-cubes/cube-1.cnf /tmp/es33-cubes/cube-1.drat
```

## Lean replay of the four-cube bridge

`CubePartition.lean` proves that an assignment of the parent satisfies
its matching two-unit cube. It checks each parsed derived document for the
complete ordered parent body and the two signed units before calling the
existing LRAT checker. `CubeTargetReduction.lean` composes the resulting
four checks with the geometric reduction. The final theorem
`es33_of_parsed_target32_four_lrats` audits to `propext`,
`Classical.choice`, and `Quot.sound`.

Add `--cube-dir /tmp/es33-cubes` to the fresh-overlay replay above. The
actual four canonical files were accepted with 474,146 rows each. Swapping
the first two files was rejected. A separate two-variable smoke case
accepted its valid LRAT, rejected the wrong cube polarity, and rejected an
invalid refutation of a satisfiable matching cube. No target cube LRAT
was supplied.

Once a derived cube has a complete LRAT, replay it from `anchor-benchmark`
with the built overlay on `LEAN_PATH`:

```sh
lean --run lean-external-input/VerifyCubeProof.lean anchor-7-32.cnf \
  /tmp/es33-cubes/cube-1.cnf /tmp/es33-cubes/cube-1.lrat 0 1
```
