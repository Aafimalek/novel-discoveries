# Order-17 accounting and first explicit-CNF Lean check

The two hosted runs cover all 33 targeted hard patterns. The first
52 certificates were regenerated and replayed in a fresh workflow;
the 26 hard cubes were separately checked by the second run. No
17-vertex graph was returned. This is not the whole 17-vertex proof.

`audit_ledger.py` reconciles evidence **by original anchor-pattern
key**, including the older certificate batches, written weighted
exclusions, two specialized one-out arguments and the hosted runs.
The resulting ledger accounts for 238 of the 253 patterns and leaves
15 specified patterns (16 surviving branches). `case-evidence.json`
is a checked-result manifest with hashes where the runner supplies
them; it is not a substitute for the proof traces. The dedicated
workflow attempts these 16 branches independently.

`Order17CoreSmoke.lean` exercises the exact Lean 4.19 LRAT checker
on a 139-clause dependency core from a real unit-propagation proof,
not a toy contradiction or a re-bit-blasted formula. `trim_unit.py`
regenerates it (use `PYTHONPATH=..` from this directory). The smoke
theorem concerns **only the explicit CNF core**. This does not prove
that the graph assumptions imply the raw CNF, or establish the
Lean case split and all other certificate replays.
