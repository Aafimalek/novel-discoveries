# Complete computational ledger; Lean verification in progress

The written reductions and independent certificate checker results
account for all 253 original order-17 anchor patterns. The final
15 patterns reduce to 16 weighted branches, all with checked LRAT
certificates in Actions run 48498669328. No 17-vertex graph was returned.
Given the written reductions and encodings, this is a computer-assisted
exclusion of order 17. It is not an end-to-end Lean theorem. The
previous unrestricted Lean upper bound remains 17.

The stage-three first Lean smoke failed: standard `decide` got stuck
reducing the checker on its variable representation. This pass
densely relabelled the variables of the same real 139-clause core.
Explicit Boolean unit reasoning passed. The stock checker's
kernel reduction also failed on this input, so CI reruns the explicit
proof. The standalone stock-checker experiment is retained as a
record of that attempt.

Use `PYTHONPATH=../hard:.. python audit_cubes.py` from this directory
to independently enumerate the hard-cube covering choices without
using the incremental symmetry pruning. The parent case census and
the earlier 238-case evidence ledger remain in their own directories.

## Lean LRAT executable replay

The Lean sources, core inputs, and replay scripts are pinned in
`SHA256SUMS`. Run `sha256sum -c order17/leanpass/SHA256SUMS` from the
package directory on an LF checkout.

The final 16 archived branches contain only RUP additions and deletions.
`VerifyFinalLRAT.lean` streams those actions through the same Lean 4.19
propagation rules used by `LRAT.check`, keeping the action numbering
consistent with the DIMACS input. Shard 4 uses the driver's sparse RUP
mode, which propagates the recorded antecedents without an array sized
to all the CNF variables. It completed case `(2, 178, 1)` with the
output `c VERIFIED (399022 clauses, 401929 LRAT actions)`. Its input
SHA-256 is `9dd739a0e91c317d7876b8d1650d049a5512f458d44ba5b79c9b0f2d948f6983`
and its proof SHA-256 is `bec9f30a16863081f35186f5fc8736a3314356414ac226e5e5ad916e889b859f`.
The workflow regenerates the CNFs,
compares them byte-for-byte with the archived inputs, rechecks the unit
preprocessing, and records the input and proof SHA-256 hashes. This replay
checks concrete certificates with a Lean executable. It does not produce
kernel theorems for those CNFs.

From `degree-five-oriented-cliques`, with the pinned toolchain and a
downloaded `order17-ledger-shard-0` artifact from Actions run
48498669328:

```sh
lean -c /tmp/order17-replay.c order17/leanpass/VerifyFinalLRAT.lean
"$(lean --print-prefix)/bin/leanc" -O3 /tmp/order17-replay.c -o /tmp/order17-replay
PYTHONPATH=order17/hosted:order17 python order17/leanpass/evidence/replay_final.py \
  0 /path/to/order17-ledger-shard-0 /tmp/order17-replay
```

For shard 4, change the shard number and artifact path and append
`--sparse` to the checker command.

## Kernel proofs for final-branch dependency cores

`FinalCore50.lean` constructs a Lean theorem of CNF unsatisfiability
for the 59 input clauses and 41 RUP additions selected from the archived
case `case-2-50-2`. It uses Mathlib's explicit proof-term builder and
checks each learned clause as a separate theorem. On Lean 4.19.0 the audit
of `branch_2_50_2` lists `[propext, Quot.sound]`.

To regenerate the core from Actions run 48498669328, download
`order17-ledger-shard-2` and run from the Lean package directory:

```sh
python order17/leanpass/evidence/compact_rup.py /path/to/case-2-50-2.cnf.gz \
  /path/to/case-2-50-2.lrat.gz /tmp/order17-core
diff -r order17/leanpass/case-2-50-2 /tmp/order17-core
lake env lean -o .lake/build/lib/lean/Order17KernelRup.olean Order17KernelRup.lean
lake env lean order17/leanpass/FinalCore50.lean
```

SHA-256 for the LF-normalized core files:

| File | SHA-256 |
| --- | --- |
| `core.cnf` | `bbb914b55aa80a5e83d3e1f89055b777f7a63f578534ae162f826a37b86f65ae` |
| `core.lrat` | `1dd21f1fb22318365e61e5878ff28d44700463d66ffd4ffcef6b6ff43ddb2d4a` |
| `input-ids.json` | `5596e2fcb46fed0ae161908d936977e1cafd72d56b4ce377f55717db4424b4c9` |

The same procedure selects 439 clauses and 96 RUP additions from
`case-2-55-2` in shard 6. Run `lake env lean order17/leanpass/FinalCore55.lean`
to audit `branch_2_55_2`, which also lists `[propext, Quot.sound]`.
The SHA-256 values for its LF-normalized inputs are
`24d49e06d5ac3482961db7240fabb35ed496ca5141cbf59bea88bc613f10ee6d`
(CNF), `a90a03d754254b48fac446ee9ffe08166bf562265eec05e650be651eb4e21bf1`
(LRAT), and `29d9bb548e091c4cd0e38298523729dfdfb1d447118e0132ba1f1340af54b17c`
(clause indices).

The extractor records the original clause indices. The links from the
core inputs back to the generated branch formulas still need Lean
theorems.

The kernel replay workflow also regenerates the dependency cores for
all archived final branches and audits each resulting theorem. It trims
unit propagation hints back through the conflict, which reduces each
of the nine unit-only branches to 24–37 input clauses. To replay one
shard locally after building the kernel driver:

```sh
python order17/leanpass/evidence/prepare_final_cores.py \
  /path/to/order17-ledger-shard-0 /tmp/order17-kernel-shard
for input in /tmp/order17-kernel-shard/Core*.lean; do
  lake env lean -j 1 "$input" || exit
done
```

The unit prepass can also be included in the explicit RUP proof.
`lift_core.py` regenerates the raw formula, matches the reduced clauses,
and transports the proof to original input clauses. For `(2, 50, 2)`
the transported core has 506 raw clauses and 509 RUP additions.
The raw formula SHA-256 is
`ecb26cbda2b4b427802ee8033bb06a8eaa5da5fe1a1126f18f04d5cfe224b185`.
The theorem `raw_branch_2_50_2` below was kernel-checked on Lean 4.19.0
with `[propext, Quot.sound]`.

```sh
scratch=$(mktemp -d)
PYTHONPATH=order17/hosted:order17 python order17/leanpass/evidence/lift_core.py \
  2 50 2 order17/leanpass/case-2-50-2 "$scratch/raw"
cat > "$scratch/RawCore50.lean" <<'LEAN'
import Order17KernelRup
set_option maxRecDepth 50000
set_option maxHeartbeats 0
factored_order17_rup raw_branch_2_50_2
  (include_str "raw/core.cnf") (include_str "raw/core.lrat")
#print axioms raw_branch_2_50_2
LEAN
lake env lean "$scratch/RawCore50.lean"
```

The same transport for `(2, 55, 2)` has 2,010 raw clauses and 1,789
RUP additions. Its raw formula SHA-256 is
`4192c7f7a743d7818711aa2aba09462443fca670c74a196d681ec92231519e10`.
`raw_branch_2_55_2` also passed with `[propext, Quot.sound]`.

All 16 final refutations can be transported and replayed against the
complete raw formulas. The replay compares the regenerated raw hashes
with the original ledger before invoking the sparse Lean executable.
Run from the package directory after compiling `VerifyFinalLRAT.lean`:

```sh
python order17/leanpass/evidence/replay_raw_final.py \
  /path/to/downloaded-shards /tmp/order17-raw /tmp/order17-replay
```

The recorded output is `evidence/raw-replay-results.jsonl`. These
checks use the executable and grant no new axioms to the graph proof.
