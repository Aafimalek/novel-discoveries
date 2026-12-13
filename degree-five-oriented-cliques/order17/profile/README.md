# Lean graph and encoding bridge checks

The kernel-checked reduction `order17_ledger_sat` in
[Order17Ledger.lean](../../Order17Ledger.lean) sends any order-17
candidate through the 253 rows to a satisfying assignment for at
least one of 299 generated CNFs. The remaining obligation is to
refute those very formulas. Separate raw DIMACS refutations and
external file comparisons alone do not discharge that obligation.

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
The script checks for missing modules before emitting the final Lean
source. It requires a successful build and an exact axiom audit.
The [handoff](../../../docs/agent-handoffs/CODEX-HANDOFF-ORDER17-2026-12-10.md)
records which checks have actually passed.

OpenAI assisted with the Lean development and replay tooling at Aafi
Khan Malek's direction.
