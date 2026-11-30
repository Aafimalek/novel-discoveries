# All 528 two-insertion slices after deleting witness point 15

**Restricted result; it does not settle the 33-point problem.**

Let `W` be the canonical 32-point witness [`../extension32/points.csv`](../extension32/points.csv)
(LF SHA-256 `f72c754dbfddf61cf8382ba00a2652a82bcb083b4d75fc56b2ef0bf361c124f3`),
and let `W'` be `W` with zero-based point 15 deleted. `W'` has 31 points with
strictly increasing first coordinates.

**Statement (restricted).** No set `P` of 33 points in the plane satisfies all of
the following:

1. no three points of `P` are collinear, and the first coordinates are pairwise distinct;
2. `P` has no seven points in convex position;
3. after sorting `P` by first coordinate, some 31 of its points have the same
   sorted triple signs as `W'`. Write `P = (p_0, ..., p_32)` in that order. This
   means there are positions `i < j` such that the remaining points, kept in
   order, have exactly the orientation sign of `W'` on every increasing triple.

Only those signs are fixed: the 31 retained points may have any coordinates
with those signs. A 33-point set may have no 31-point subset with this
x-sorted sign pattern for any direction of the first coordinate. Such a set is
not covered here.

The proof is a case split over the final positions `(i, j)` of the two other
points, `0 ≤ i < j ≤ 32`, which gives `C(33,2) = 528` slices. Each slice is the formula
of [`../replacement32/stage.py`](../replacement32/stage.py) `points.csv 15 i j`. The
[replacement32 README](../replacement32/README.md) argues in writing that any `P` with
the hypotheses above satisfies the slice for its `(i, j)`. That argument uses the
sorted signotope rule, four-set parity, heredity of convex position, and
the fact that `W'` itself has no convex seven-set. The independent exact C++ hull
checker [`witness_hull_check.cpp`](../extension32/witness_hull_check.cpp) confirmed that
fact for deletion 15 in the [replay record](../replacement32/replay-output.txt):
2,629,575 seven-subsets were checked and none was convex. The input mapping and
the case split have no Lean audit.

## Result

[`delete15.jsonl`](delete15.jsonl) has one row per slice (SHA-256
`18855f7772b8ff825da6e4b49a46ded3296bc547fca027dc1a5be5205fc57b34`).
Each row gives the Kissat exit code, solver seconds, and the SHA-256 of the exact
DIMACS, the DRAT proof, and the LRAT produced by DRAT-trim. `checked: both` means DRAT-trim printed
`s VERIFIED` and the separate `lrat-check` exited 0 with `c VERIFIED` on the
same ordered DIMACS. [`summarize.py`](summarize.py) reports:

```
deletion 15 rows 528 expected 528
duplicates [] missing 0 extra []
kissat_exit=20 checked=both: 528
solver seconds: total 971.6 max 12.07
not closed: []
```

All 528 slices are UNSAT and both checkers accepted every slice. The 528 DIMACS files are
pairwise distinct. 507 LRAT hashes are distinct: one proof text is shared by 13
slices and another by 10, among the slices whose second inserted point is
last (`j = 32`). A DRAT/LRAT pair refers only to clause positions, so this is
possible. Each pair was checked against its own DIMACS.

The proofs were deleted after checking (`sweep.sh` keeps hashes only), so they are
not archived. Kissat was deterministic here: slice `15-15-16` reproduced the DIMACS, DRAT and
LRAT hashes committed in [`../replacement32`](../replacement32/README.md)
(`99611b76…`, `7c32530a…`, `8d74b2bc…`). A replay regenerates every proof:

```sh
TOOLS=/path/to/tools KTIME=600 bash sweep.sh 15 "$(mktemp -d)"
python3 summarize.py "$OUT/delete15.jsonl"
```

`sweep.sh` expects `$TOOLS/kissat/build/kissat`, `$TOOLS/drat-trim/drat-trim`,
and `$TOOLS/drat-trim/lrat-check`. It is resumable and appends one JSON row per slice.

| Item | SHA-256 / version |
|---|---|
| `sweep.sh` | `02797fa71ec37abe2c6b6e392769893962ac86576b34dea8d06442d0d4685e73` |
| `summarize.py` | `fa7b9c6d3bc7e1e996ea4193f73711cc3b2c266838f929b80604e25ddeec4f4d` |
| `../replacement32/stage.py` (deletion-15 sweep source) | `3109f44456ce185bf2365b450b231ea9c8abc34bf059d66013132c99525c4741` |
| `../extension32/signotope_cnf.py` | `9a2e67cd014b069455e7dfd41f53b9b6ef829c1016b3723b1306bd0144fb43cc` |
| `../extension32/extension32.py` | `dadcd106ba164f7637e6c86229d63ae9e74ae7d9a68cfd1bf390e73de730699f` |
| Kissat 4.0.4 at `8af8e56f`, this build | `7af922816deb724feba81b32159ce48c47b6ce51be3a6289747008ab35e04bfa` |
| DRAT-trim at `2e3b2dc0` | `463a21fd1b8214280c55dfc32c4faf845c765cf98d54334e5d01c8c09bd76cef` |
| `lrat-check` (same checkout) | `e9a774c0a87e01c072a507366adf5a95a02a2fca277822f0a2c6ade653787a14` |

Run: Ubuntu under WSL2, CPython 3.14.4, `nice -n 12`, 600 s Kissat cap (never
reached), finished 2026-11-30. The Kissat binary hash differs from the one in
`../replacement32` (`bcfe2d80…`). It is a separate build of the same commit, and
it produced the same proof bytes for 15-15-16.

## Scope and ordered-sign classes

The equality relation on the 32 deletions has exactly nine classes
when signatures are listed on the retained points in increasing first
coordinate order.

| Representative | Equivalent deleted labels |
|---:|---|
| 0 | 0 |
| 1 | 1–5 |
| 6 | 6–8 |
| 9 | 9–11 |
| 12 | 12–15 |
| 16 | 16–19 |
| 20 | 20–22 |
| 23 | 23–25 |
| 26 | 26–31 |

The exact audit calculates each 31-point signature by filtering the
32-point list of translated determinants and independently by the
shoelace formula on the retained points. It compares all 143,840 signs
and verifies the complete 528-row receipt for deletion 15.

For any fixed insertion slots ((i,j)), the formula builder numbers
unknown triple and four-set variables by their sorted positions.
Specialization only uses the signs of triples on retained positions.
The old convex-subset traversal depends on these signs as well.
Therefore two deletions with identical signatures give byte-identical
DIMACS formulas for the same slots. The existing 528 checked
refutations for deletion 15 apply directly to deletions 12, 13 and 14.
They cover 2,112 labelled slices of one sign class.

The other eight sign classes remain open as full sweeps. One slice of
class 0 has an [archived refutation](../replacement32/README.md#restricted-slice-after-deleting-the-first-witness-point).
The anchored target and its quartet cubes are a separate route.
[Cube-and-conquer](../cube-and-conquer/README.md).

```sh
python3 -B audit_deletion_classes.py
```

The [audit log](deletion-sign-classes.log) pins the witness, signatures,
sweep receipt, and formula source.

A [fresh bytewise control](../replacement32/README.md#bytewise-transport-control-for-deletion-12)
regenerated the deletion-12 and deletion-15 inputs for slots
`(15,16)` and replayed the archived certificate with both checkers.
