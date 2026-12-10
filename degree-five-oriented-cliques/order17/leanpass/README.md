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
