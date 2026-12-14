# Lean graph and encoding bridge checks

The kernel-checked reduction `order17_ledger_sat` in
[Order17Ledger.lean](../../Order17Ledger.lean) sends any order-17
candidate through the 253 rows to a satisfying assignment for at
least one of 299 generated CNFs. [Upper16.lean](Upper16.lean) imports
the 299 indexed refutations and rules out a candidate of order 17.
The theorem `DegreeFiveOClique.upper16` applies to arbitrary finite
vertex types. Its [Lean 4.19.0 audit](Upper16.audit.txt) lists only
`propext`, `Classical.choice` and `Quot.sound`. The corollary
`maximum16` combines this upper bound with the published witness.

The checked build used a fresh directory for the 76 project modules,
cached external dependencies, and the generated proof modules listed
by index in [linked.tsv](linked.tsv). After verifying 9,078 generated
module hashes, the final command
`python order17/profile/assemble_ledger.py --build "$links"` ran with
the fresh package and dependency search path. It exited with code 0.
The checked source is kept here outside the default Lake roots because
the indexed imports occupy about 355 GB unpacked.

## Reproduce the checks

Run from `degree-five-oriented-cliques` with the pinned Lean 4.19.0
toolchain. Start with a fresh checkout for a clean build.

```sh
sha256sum -c order17/leanpass/SHA256SUMS
lake exe cache get Mathlib.Tactic Mathlib.GroupTheory.Perm.Cycle.Factors
LEAN_NUM_THREADS=2 lake build
keys=$(mktemp)
lake env lean --run order17/profile/ExportLedger.lean > "$keys"
python order17/profile/check_ledger_keys.py "$keys"
lake env python order17/profile/check_support.py
lake env python order17/profile/assemble_ledger.py --test
```

The keys file lists the zero-based ledger index, stage, side, row,
and any flag count and cube index. The comparison verifies the order
against the computational records. The SHA-256 of the LF-normalized
output is `b103683641453f79726e6e9d6964879ec79ddf33760d08a8d8b96c0bed36a208`.

The assembly test uses the explicit hypothesis `∀ i < 299, Refuted i`.
It checks all 299 index positions and the deduction from the existing
order-17 upper bound. It cannot establish the unconditional theorem.

## Complete replay from sources

The following Bash commands use the `keys` file from the previous step.
They generate fresh certificates without downloading Actions artifacts.
Use an empty external build directory. The distributed replay produced
about 355 GB of uncompressed Lean modules plus intermediate files.
Large branches can take hours each. Set `ORDER17_WORKERS=1` for one
compiler worker in addition to the RUP process. The units are grouped
for prefix reuse. Non-unit indices can be distributed independently.

```bash
set -euo pipefail
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=1 ORDER17_WORKERS=1
build=$(mktemp -d)
for group in {0..11}; do
  lake env python order17/profile/unit_groups.py "$group" 12 "$build"
done
while read -r index stage rest; do
  if [[ "$stage" != unit ]]; then
    lake env python order17/profile/replay_branch.py "$build" "$index" --regenerate
  fi
done < "$keys"
lake env python order17/profile/assemble_ledger.py --build "$build"
```

The final generator writes `$build/Upper16.lean`. On an LF checkout,
`cmp "$build/Upper16.lean" order17/profile/Upper16.lean` checks
that its source matches the audited copy.

The default Lake build covers the package modules. Each generated
link depends on the kernel replay of its own certificate. Keep the
`.olean` outputs together for assembly. If resources permit, set
`ORDER17_WORKERS=2` to check two transition blocks concurrently.

## Link a refutation

The first unit job has ledger index 1, side 1 and row 1. The
[unit workflow](../../../.github/workflows/degree-five-order17-link.yml)
runs 12 groups with a 320-minute deadline per group. The
[search workflow](../../../.github/workflows/degree-five-order17-search-links.yml)
covers 40 base and 18 strengthened cases with a 340-minute limit per job.
The [archive workflow](../../../.github/workflows/degree-five-order17-archive-links.yml)
allows 355 minutes per pilot, final or cube proof. Each job uses the
hosted runner's memory limit and at most two simultaneous compiler
checks, plus a single proof replay. Keep the build directory outside
the checkout.

```sh
build=$(mktemp -d)
lake env python order17/profile/link_unit.py 1 1 1 "$build"
lake env python order17/profile/link_unit.py 2 1 2 "$build" --share 1 272
```

The second invocation imports the first 272 checked steps from index 1.
Lean checks equality of the two source prefixes before `reuse_snapshot`
transfers the state. A shared prefix does not discharge the second
row's own occurrence check or any remaining transitions. The first
328 assertions can be shared by base rows with the same side and
four degrees, using the proved `take_degrees` identity.

For a search job, put CaDiCaL from the pinned toolchain on PATH.
For an archive, pass the extracted directory containing `results.jsonl`
and the corresponding compressed CNF and LRAT files. For example,
index 145 uses `order17-ledger-shard-2` from run 48498669328.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake env python order17/profile/replay_branch.py "$build" 0
lake env python order17/profile/replay_branch.py "$build" 145 --archive "$archive"
```

[verified-archives.tsv](verified-archives.tsv) records the complete
formula, solver input and LRAT SHA-256 hashes for each of the 94
archived indices. The last two digests are over decompressed files.
Use the artifact name without the `.zip` extension in `gh run download`.
The pilot, cube and final runs are 48490207491, 48493786674 and
48498669328 respectively.

If an archived input expires, replace `--archive "$archive"` with
`--regenerate`. This reconstructs the solver input, checks its recorded
SHA-256, runs CaDiCaL from the Lean toolchain, and uses the same
transport and proof checks. Solver versions can produce different
LRAT proofs of the same formula. The theorem still requires the new
proof to pass the complete kernel replay.

Use `--prepare-only` to regenerate inputs and compact the proof without
running Lean. These commands can take hours. The default setting uses
one compiler worker. Set `ORDER17_WORKERS=2` to allow two independent
blocks to be checked concurrently. Large inputs use bounded subtrees
of the proof context and split the final counting assertion at operand
boundaries. Every transition carries the exact prior compiler state.

The script regenerates and checks the raw unit proof before invoking
`link_ledger.py`. For other proofs, keep the output of
`check_kernel_blocks.py --raw ... --output "$build"` and pass the
index, original CNF, input-ID JSON, last replay module, proof name,
empty-clause ID and build directory to `link_ledger.py`. Use a distinct
proof name for each input. All modules needed for assembly must be
present in the same build directory.

* `ExportTrace.lean` proposes assertion boundaries and allocations.
  The `trace_refl` command submits a reflexivity term to the kernel
  for every proposed transition of `programAt i`.
* `occurrences` checks that every premise selected by the RUP proof
  occurs in the proposed blocks. `snapshot_unsat` combines this check,
  the compiler transitions and the empty-clause proof.
* A successful run exports `Trace<i>.refuted : Refuted i` and prints
  its axioms. The program is selected by the Lean ledger itself.

Only once all 299 linked modules exist, run
`lake env python order17/profile/assemble_ledger.py --build "$build"`.
The output `Upper16.lean` uses `upper16` to prove `no_order17` and
combines the bound with `known_lower16` to prove `maximum16` as an
`IsGreatest` statement. The same deductions are exercised in test mode,
where all three statements take the explicit ledger hypothesis.
The script checks for missing modules before emitting the final Lean
source. It requires a successful build and an exact axiom audit.
The [handoff](../../../docs/agent-handoffs/CODEX-HANDOFF-ORDER17-2026-12-10.md)
records which checks have actually passed.

## Collecting and rechecking the distributed builds

The pinned Actions runs in `collect_links.py` build the indexed
proofs on clean runners. Their shared Lean definitions are identical.
Later runs add support lemmas for large certificates. With Python 3.11+
and GitHub CLI access, use a new directory on a filesystem that supports
hard links. The system `tar` must support Zstandard.

```sh
links=$(mktemp -d)
python order17/profile/collect_links.py "$links" --watch
```

Search group 3 was interrupted before it could upload modules. To
supply its five indices from a fresh local replay on the same filesystem,
use the following commands after setting the toolchain PATH as above.

```sh
local_build=$(mktemp -d)
lake env python order17/profile/replay_branch.py "$local_build" 8 35 110 188 204
lake env python order17/profile/collect_links.py "$links" --add-local "$local_build"
```

The second command checks the local ranges in Lean before installing
the modules. Each local receipt records the installed indices and hashes
separately from hosted jobs. For the complete collection, run

```sh
python order17/profile/collect_links.py "$links" --verify-only
lake env python order17/profile/audit_links.py "$links"
```

The collector checks the run, commit, artifact digest and module hashes.
It requests at most two 64 MiB ranges at a time. Restart the command
in the same directory to resume a partial download. A complete ZIP
must match GitHub's digest before extraction.
It keeps completed indices from partial jobs and reports missing ones
with a nonzero exit code. To audit a partial local build, pass the index
numbers explicitly, for example
`lake env python order17/profile/audit_links.py "$build" 1 2`.
The audit imports those modules and proves each contiguous range by
joining the indexed refutations. Neither file integrity nor the partial
range audit substitutes for the final Lean theorem.

[linked.tsv](linked.tsv) lists all 299 links used for the final audit.
Each row identifies the ledger index, stage, run and job
and gives SHA-256 digests of the complete CNF, LRAT, generated final
link source and artifact ZIP. For unit cases the LRAT is the compact
proof. For local rows the last digest covers the local module receipt.
The inventory is evidence for reproducibility. Lean uses the actual
indexed theorems, independently of the inventory.

To rebuild every package module without the package's existing build
directory in the Lean search path, run
`lake env python order17/profile/rebuild_sources.py "$fresh"` with a
new path after fetching the dependencies. This uses one Lean worker,
checks the manifest and compiles in import order. Use the resulting
directory and the cached external dependency directories on `LEAN_PATH`
when running the range and final audits. Generated proof modules are
built separately by the replay commands above.

OpenAI assisted with the Lean development and replay tooling at Aafi
Khan Malek's direction.
