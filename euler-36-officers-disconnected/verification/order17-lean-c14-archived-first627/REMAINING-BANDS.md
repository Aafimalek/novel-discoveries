# C15–C17 terminal certificate staging

This runner extends the reviewed first-256-addition procedure without changing
the two Lean drivers. It pins each pure-RUP core and full trace to the same
SHA-256 values as `stage-other-prefixes.py`, checks the known 128/256 raw IDs, and
keeps deletions in their original positions. All later modules import their
predecessor and use the original `first128` declaration as their shared clause
namespace. The terminal module is named `C15KernelTerminal`, `C16KernelTerminal`
or `C17KernelTerminal` for the geometry replay.

From this directory, after the [original case recovery](CONTINUATION.md#numbered-cases-and-c14-geometry),
start with one new band beyond the existing checkpoint:

    python3 test-replay-remaining-bands.py -v
    python3 replay-remaining-bands.py 15 /tmp/c14-c17/c15.core.cnf \
      /tmp/c15-c17-rup/c15.lrat /tmp/c15-through384 --bands 3 \
      --lean "$LEAN_BIN"

Set `LEAN_PATH` to the pinned Mathlib package libraries. Without `--lean`, the
runner only stages sources and writes the input-prefix plan. With `--lean` it
extends the staged `prefix.lrat` before each process, checking each prefix hash
against the pinned source and requiring the expected named axiom audit and a
fresh object. Each process defaults to 180 seconds. The full batch omits
`--bands`; use a separate output directory. Staging and successful replay
receipts are distinct. This runner does not verify the geometry link.

## What was checked in this tranche

Four Python tests passed: all three case plans and their dependency chains,
retention of deletions, malformed-proof rejection, and CLI rejection of an
unpinned core. Real-format control: the bundled C14 sorted LRAT decompressed
to SHA-256 `bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101`
and the scanner recovered 5,085 additions, raw checkpoint 11,673 and terminal
raw ID 17,658. Independently, the exact bundled C14 core and LRAT passed
`lrat-check` from DRAT-trim revision
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985` (8,825 input clauses).
No C15–C17 Lean replay was run in this tranche. Their verified prefix remains
256 additions each.
