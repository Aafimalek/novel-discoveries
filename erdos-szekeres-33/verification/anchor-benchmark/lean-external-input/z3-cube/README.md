# Independent bounded search on ES33 cube 1

This uses the [Z3 C API](https://z3prover.github.io/api/html/group__capi.html)
SAT tactic, rather than the earlier Kissat run. The parent is the
[pinned external input](../README.md). The independently regenerated
8,630,171-byte parent matched SHA-256
`7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95`.
All four independently reconstructed cube files matched the staged hashes.
For cube 1, the units are −1 and 2, and adding them as two extra assertions
is the same conjunction as the staged 474,146-row cube, whose file hash
is `3f76ef7d9a403d86196de3b743d2254a34ea68887cf48ed7821142b45021ae00`.

Use Python 3 and an available shared libz3. The test used Z3 4.13.3.0;
the Linux library had SHA-256
`7accc397d4ac387468b09489bdaff9d82bfac4ca6a7e339b8fbb2167edf9c1c0`.
From the anchor-benchmark directory:

    timeout 95 python3 lean-external-input/z3-cube/replay-z3.py \
        anchor-7-32.cnf --target --unit=-1 --unit=2 --seconds 65 --model cube1.model

Two tiny controls produced SAT and UNSAT, and the satisfying model was
rechecked row by row. The driver similarly rechecks any target model
against all input rows and added units. A Boolean model would not by
itself be a realizable 33-point counterexample. An UNSAT report would
not by itself be a proof suitable for the Lean LRAT bridge: this driver
does not emit LRAT. An UNKNOWN result gives neither conclusion.

The target run returned `UNKNOWN timeout` at the 65-second solver limit;
the wrapper completed without an outer kill. See [the receipt](cube1.log).
There is no target model or certificate and the ES33 theorem remains open.
The next search should change the split or the realization strategy rather
than repeat this same bounded run.
