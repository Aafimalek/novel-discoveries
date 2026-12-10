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
densely relabels the variables of the same real 139-clause core and
tries two kernel-only approaches in separate jobs:
explicit Boolean unit reasoning and the library checker with kernel
reduction. Neither test, even if successful, proves the graph
normalization or covers the many other certificates.

Use `PYTHONPATH=../hard:.. python audit_cubes.py` from this directory
to independently enumerate the hard-cube covering choices without
using the incremental symmetry pruning. The parent case census and
the earlier 238-case evidence ledger remain in their own directories.

## Lean LRAT executable replay

The final 16 archived branches contain only RUP additions and deletions.
`VerifyFinalLRAT.lean` streams those actions through the same Lean 4.19
propagation rules used by `LRAT.check`, keeping the action numbering
consistent with the DIMACS input. The workflow regenerates the CNFs,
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
