# Research continuation handoff (2026-11-29)

This is the current checkpoint, superseding the older frontier list in
[CODEX-HANDOFF.md](CODEX-HANDOFF.md). It merges the seven Codex research
lanes and the five subsequent additive branches into main. It does not
assert that a full post-merge suite was rerun or that any open conjecture
has been solved.

## Start here

Fetch origin and base isolated worktrees on the handoff commit, without
resetting or cleaning anybody's checkout. Inspect `git status` and look
for newer work first. Read the local proof notes and pin exact external
inputs, toolchain and dependencies before re-running. Start separate
bounded lanes in parallel as resources allow. Do not run long tasks
serially when a light independent check can proceed, and do not overload
RAM or reserve all cores. Spend the first tranche on the strongest
concrete targets below, with Euler as the first formalization priority.
State actual runs and limits. After two similar stalled attempts, switch
method, split the job, or move to another lane, not just another seed.

## Seven lanes and first deliverables

1. **Euler 36 officers / minimum maximal placement.** Exact minimum 18
   already has an independently checked computational proof. C14 now
   has the exact geometry-to-contradiction Lean theorem. C15–C17 have
   complete independent pure-RUP certificates and 256 kernel-checked
   additions each; the full refutations and geometry links remain open.
   Read [remaining bands](../../euler-36-officers-disconnected/verification/order17-lean-c14-archived-first627/REMAINING-BANDS.md)
   and [geometry links](../../euler-36-officers-disconnected/verification/order17-lean-c15-c17-geometry-link/README.md).
   Recover the pinned raw inputs and Lean/Mathlib first. Check C15
   through 384 on a clean overlay, then close its terminal theorem and
   geometry link. Repeat for C16–C17. Audit the remaining family
   reductions and cases needed for the full minimum result; these three
   certificates alone are not a full bound.
2. **Nine separated subset sums.** Lean has the 149 lower bound and 161
   construction; exact optimum still 149–161. [Shared-square continuation](../../nine-separated-subset-sums/verification/integer-gap/shared-square-cover/README.md)
   requires eight disjoint signed squares with common flip lengths. Start
   from all 270 audited cuts, including the final 56 not yet fed into
   another solve, or encode the stronger joint square cover directly.
   Verify candidate weights against every required subset sum using
   exact arithmetic. A relaxation or a candidate rejected by exact
   checks is not a new bound.
3. **Frankl height six.** One source with exactly six isolates is closed
   in writing and exact computation, not Lean. For seven and eight
   isolates respectively the first unexcluded larger-trace omission
   counts are [6](../../frankl-height-six/verification/one-source-many-isolates/seven-isolates-omissions/five-omissions.md)
   and [41](../../frankl-height-six/verification/one-source-many-isolates/eight-isolates-omissions/forty-omissions.md).
   Try the seven-isolate count 6, or address the chain and source-avoiding
   slice constraints at eight-isolate count 41. Seek a reusable structural
   argument rather than indefinitely moving a finite cutoff. Formalize
   the comparable-slice join obstruction separately.
4. **Width-three 1/3–2/3.** [Weighted low anchors](../../width-three-posets/verification/weighted-low-anchors/README.md)
   improve the local ordinary-rank test at one cut; no whole-class
   extension or new Lean proof yet. Search for a whole branch whose
   candidate cuts all pass the new rule but not the old one, or derive
   a propagation rule using the conditioned comparison constraints.
   Formalize clipping and the weighted-anchor budget as independent
   lemmas. A synthetic histogram is not a poset counterexample.
5. **Erdős–Szekeres at 33.** The pinned target has 37,365 variables and
   474,144 clauses, with [a checked conditional Lean bridge](../../erdos-szekeres-33/verification/anchor-benchmark/lean-external-input/README.md)
   for the exact four cubes. No target proof or realizable counterexample.
   Kissat and [a bounded Z3 run](../../erdos-szekeres-33/verification/anchor-benchmark/lean-external-input/z3-cube/README.md)
   timed out. Change the split or use a stronger realization strategy.
   For UNSAT, obtain and replay exact certificates for an exhaustive
   partition and check the transport in Lean. For SAT, demand exact
   coordinates, general position, and an independent no-heptagon check.
6. **Hadwiger–Nelson.** [The 43,219-point cyclotomic additive ball](../../hadwiger-nelson/verification/cyclotomic-additive-ball/README.md)
   has a checked six-coloring. This does not improve the plane bound
   of six or seven. Change the construction rather than enlarge the same
   family without a reason; target a seven-chromatic finite unit-distance
   graph with exact coordinates and color-exclusion certificate, or a
   genuine six-coloring of the plane.
7. **Scoped circuit lower bound.** [The Singer shared-circuit argument](../../pequalnp-contribution/verification/singer-shared-synthesis/README.md)
   proves 24 gates in writing with supporting Lean lemmas. The exact
   56-gate task remains open. Preserve the pinned normalized flag, gate
   basis, and acceptance/rejection conditions; strengthen the structural
   gate bound or certify a correctly encoded finite orbit. This is not
   a solution to P vs NP.

## Verification and delivery

For each lane produce theorem statements, exact assumptions, a replay
command, input hashes, successful logs, limitations and next actions.
Keep SAT models, UNSAT certificates, written proofs, and Lean results
separate. Use clean pinned builds, no `sorry` or project axioms, and
`#print axioms` on each formal endpoint; do not substitute native or
external runtime acceptance for a kernel proof. Independently replay
decisive certificates. Distinguish theorem, special case, checked
computation, and unfinished experiment in every status report.

Commit only scoped work to separate research branches and push those
branches. Do not force-push, change paper provenance, or merge to main
without a fresh instruction. Do not submit externally or claim prizes
or priority. Deliver commit links, the strongest completed checks, and
honest blockers and next steps. A time limit is not mathematical evidence.
