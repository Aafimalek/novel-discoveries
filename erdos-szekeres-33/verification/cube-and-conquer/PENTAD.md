# Five-label packet trees for the five canonical cubes

The exact anchored target and each of the five reflection-canonical
cubes are those of the [Lean reduction](../anchor-benchmark/lean-external-input/packet-split/README.md#reflection-five-cubes-suffice).
This checkpoint refines those cubes into small, exhaustive trees using
geometry-motivated decision variables. No canonical root is refuted by
this checkpoint.

Use the five labels `(0, 10, 16, 21, 31)`. Branch in the sorted-triple
order on the six orientation bits involving the added label 16:
`240, 350, 360, 3515, 3525, 4460`. Retain all 474,144 ordered parent
clauses. An internal node branches on both signs of the next variable.
A branch can terminate early only if the four canonical units and the
path units yield a unit conflict in the 30 existing signotope packet
clauses on these five labels. All other branches reach depth six.

The independent verifier checks the target SHA and the full ordered
row binding of each canonical root, compares the thirty packet rows
to their exact parent IDs and replays every recorded conflict.
It verifies all trees bottom-up by collapsing a pair of opposite
children to their common prefix, rejecting missing siblings and
prefix collisions. One root left after these collapses proves every
Boolean assignment follows a listed path. This structural check does
not depend on the SAT solver, its cube generator or its exit status.

| Canonical cube | Leaves | Packet RUP | Open |
|---|---:|---:|---:|
| 0000 | 23 | 14 | 9 |
| 0001 | 22 | 15 | 7 |
| 0011 | 24 | 16 | 8 |
| 0111 | 22 | 15 | 7 |
| 1111 | 23 | 14 | 9 |
| Total | 114 | 74 | 40 |

The four previously committed diagnostic trees at depth ten each
passed the independent coverage check, with 1,024 leaves each. Their
recorded solver timeouts remain inconclusive. The existing 245-leaf
hexagon control passed the same tree check. Removing one leaf from
the new `0011` tree was rejected.

## Replay and restricted solving

From this directory with CPython 3.13.17, let `TARGET` denote the exact
`anchor-7-32.cnf` and `OUT` a fresh directory.

```sh
python3 -B stage_pentad.py "$TARGET" "$OUT"
python3 -B verify_pentad.py "$TARGET" "$OUT"
python3 -B verify_pentad.py "$TARGET" "$OUT" --extract 0011 1 "$OUT/pilot-rup"
python3 -B verify_pentad.py "$TARGET" "$OUT" --extract 0011 2 "$OUT/pilot-open"
```

The extraction command uses a one-based leaf number and writes the
exact derived CNF. A terminal packet-conflict leaf also gives an
explicit one-addition LRAT. The open pilot `0011:2` adds
`-240 -350 -360 -3515 -3525 4460` to canonical root `0011`.

A bounded run on the open pilot uses the pinned Kissat, with factor
disabled for pure-RUP composition:

```sh
(ulimit -v 2500000; timeout 60 nice -n 10 "$KISSAT" --unsat --factor=false \
  "$OUT/pilot-open/leaf.cnf" "$OUT/pilot-open/leaf.drat")
```

An exit 20 requires DRAT-trim conversion and verification plus
independent `lrat-check` on the same input. A SAT assignment needs
independent geometric realization. Once all leaves of one canonical
root are independently checked, use the existing `make_tree.py`
and `compose_lrat.py` with that root as the parent and replay the
resulting root LRAT. Repeat separately for all five roots before
using the final Lean reflection reduction.

The open pilot exited 124 after 60 seconds. It produced a partial
DRAT and did not close the leaf. The separate original LRAT checker
accepted the packet-conflict pilot `0011:1` on its exact derived
input. These are recorded in [the pilot logs](pentad-pilots.txt).
A subsequent serial run accepted all 74 packet-conflict leaves
on their exact ordered inputs. [All checker receipts](pentad-lrat/README.md).

A different open pilot used the all-positive five-label packet in
canonical root `1111:23`, and switched Kissat to `--sat` with seed 13.
It exited 124 after 50 seconds. [Input, partial trace hash and solver log](pentad-positive-pilot.txt).
The [partition receipt](pentad-replay.txt) gives the exact hashes and
independent tree and packet checks.

## Full-formula propagation and a sixth label

A bounded computation probed the exact full formula under every
pentad leaf. It found unit conflicts in the same 74 leaves as the
local packet checks. The independent Python LRAT hint interpreter
replayed each of those full-formula conflicts against the original
ordered clauses and the appended path units. The remaining 40 leaves
assigned between 8,725 and 8,908 variables by unit propagation and
had no unit conflict.

For each open leaf, the pilot added label 15 to the five-label set
and probed both signs of each of its ten new triple orientations.
None of the 800 additional probes produced a unit conflict. This
is an inconclusive search on all 40 leaves, which remain open.
Assignments made by propagation are partial Boolean assignments.

```sh
g++ -std=c++20 -Wall -Wextra -Werror -O3 global_unit_probe.cpp -o "$WORK/global_unit_probe"
(ulimit -v 2500000; python3 -B replay_global_unit.py "$TARGET" "$OUT" \
  "$WORK/global_unit_probe" "$WORK/global-unit")
```

The [pilot receipt](global-unit-pilot.log) pins the exact parent,
compiler, scripts and ordered results. The next split can rank
choices by the minimum number of additional forced variables over
the two signs. Any such proof still needs both sibling refutations.

The balanced split selects leaf `0000:18` and variable 4285 by
maximizing the smaller propagation gain across both signs among
the 400 measured choices. The selected leaf propagates 8,779
variables. Its opposite signed children propagate 8,836 and 8,835.
The independent tree checker verified both children form one
exhaustive split of the selected leaf. [Exact input hashes and
replay receipt](global-unit-balanced-split.log).

```sh
python3 -B select_global_unit_split.py "$TARGET" "$OUT" \
  "$WORK/global-unit/results.txt" "$WORK/balanced"
python3 -B verify_tree.py "$WORK/balanced/sibling-paths.txt" --variables 37365
```

Run Kissat and both proof checkers separately on the exact
`negative.cnf` and `positive.cnf` inputs to close this leaf.

The bounded Kissat run on each child exited 124 at 29 seconds.
Both generated partial traces and both children remain open.
The [solver receipt](global-unit-balanced-solver.log) pins the commands,
input and partial trace hashes. The next method uses restricted
two-insertion formulas with different retained witness signs.
