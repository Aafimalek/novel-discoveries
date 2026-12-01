# Claude handoff: research continuation

This supersedes the proof frontiers in [the earlier handoff](CODEX-HANDOFF-2026-11-29.md).
It records work from eight research branch tips. Their original branch refs are
preserved. The merge was verified as a file union, not as a fresh Lean build.

## Order of work

1. **Euler: closest to a finished formal result.** The exact minimum of 18 is
   established computationally. C14–C16 have Lean geometry exclusions. For C17,
   use the [serial checkpoint](../../euler-36-officers-disconnected/verification/order17-lean-c15-c17/README.md)
   (10,785 of 31,451 additions) and the
   [parallel replay](../../euler-36-officers-disconnected/verification/order17-lean-c15-c17/parallel-bands/README.md)
   (terminal theorem conditional on seed clauses). Use the pinned input archive
   and reuse only objects with matching receipts. Finish and join the C17 bands,
   then finish the [geometry link](../../euler-36-officers-disconnected/verification/order17-lean-c15-c17-geometry-link/README.md)
   (11 of 16 sections checked). Audit the all-used composition and every other
   family needed for the full minimum theorem before calling it end-to-end.
   At four overlapping Euler paths, canonical files are from the serial
   branch and the parallel versions are kept beside them as
   `*.parallel-handoff.*`. The separate parallel branch remains a runnable
   checkout of that checkpoint.
2. **Nine separated subset sums: the ID0/m=9 duty is closed; the bounds are
   still 149–161.** An exact branch-and-bound over the real weights closes
   that duty. It branches on the sign pattern of each anchor prefix and on
   unit-separation signs. The [certificate](../../nine-separated-subset-sums/verification/integer-gap/anchor-separation/README.md)
   has 68,176 Farkas leaves, is checked by a standard-library verifier, and
   comes with negative and non-vacuity controls. The pair-square loop is
   superseded for this duty. Next: obtain or regenerate the pinned continuous
   sources of the remaining 171 duties and run the same `anchor_bb.py`
   method on them. A bound of 150 needs every duty closed. Validate all
   subset sums for any new construction. A rejected relaxation is not a
   bound.
3. **Width three: strong near-term formalization target, not a solved conjecture.**
   The [weighted-anchor bridge](../../width-three-posets/verification/weighted-low-anchors/README.md)
   is Lean-checked and the 77-cut example passes exact replay. Connect the bridge
   to a complete block-propagation theorem with explicit assumptions and scope.
4. **Frankl height six.** For the one-source cases, the first unexcluded larger
   omission counts are [8 for seven isolates](../../frankl-height-six/verification/one-source-many-isolates/seven-isolates-omissions/seven-omissions.md)
   and [42 for eight](../../frankl-height-six/verification/one-source-many-isolates/eight-isolates-omissions/forty-one-omissions.md).
   Reuse the checked slice lemmas and move toward a structural argument; those
   lemmas do not formalize the full exclusions.
5. **Erdős–Szekeres 33.** The [spread-quartet partition](../../erdos-szekeres-33/verification/anchor-benchmark/lean-external-input/packet-split/README.md)
   excludes eight of sixteen assignments and has a Lean reduction to the eight
   survivors, not a full proof. Change the split or realization strategy, and
   test the [next restricted replacement input](../../erdos-szekeres-33/verification/replacement32/README.md)
   (delete 15, insert at 14 and 16) as a separate task. A Boolean SAT
   assignment is not a geometric witness.
6. **Scoped Singer circuit problem.** [31 gates](../../pequalnp-contribution/verification/singer-shared-synthesis/README.md)
   are required by a written proof with supporting Lean lemmas. Formalize
   fanout deletion and strengthen the bound toward 56 while keeping the
   normalized gate basis and exact witness semantics. Not P vs NP itself.
7. **Hadwiger–Nelson.** The two
   [residue lifts](../../hadwiger-nelson/verification/residue-geodesic-lift/README.md)
   are exactly four-chromatic, despite the quotient needing at least five.
   This does not improve the plane's six-or-seven bound. Change construction
   or pursue a genuine six-coloring; edge-surjectivity alone is insufficient.

## Evidence

Use pinned Lean and exact inputs. Keep independent bounded worktrees, with
concurrency limited by RAM. For each accepted endpoint include the exact
theorem, input hashes, replay commands, successful logs and axiom audit.
No `sorry`, added project axioms, or reliance on unchecked native/runtime
verdicts for kernel claims. Independently check decisive certificates.
Report partial results and timeouts honestly and preserve checkpoints.
Push scoped research branches, not main; do not submit externally.
