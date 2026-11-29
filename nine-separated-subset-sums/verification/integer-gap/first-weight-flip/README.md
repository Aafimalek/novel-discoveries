# First-weight flip cuts for one nine-weight relaxation

For the same fixed `m=9` capacity duty and central orientation ID0, the
[prior 1,703-row replay](../singleton-tail-sieve/README.md) returned a
feasible integer vector. It cannot represent actual first-six signed
magnitudes. When cell 216 is occupied and no occupied cell can exceed
426, the largest noncentral magnitude is 426: all other fixed anchors
are at most 318, and the central magnitude `S6` is at least 433.
Thus the smallest first-six weight `x1` satisfies
`2*x1 = S6 - 426` in `[7,12]`.

Flipping the sign of `x1` in a six-sign vector pairs every positive
absolute magnitude (a) with a distinct positive absolute magnitude
(b). Equality would give two non-complementary sign patterns with the
same absolute sum, contrary to separation. Every pair satisfies
`|a-b| = 2*x1` or `a+b = 2*x1`. The check uses closed interval
overlaps to give a superset of possible partner cells and anchors.
Pair candidates in the same anonymous cell are omitted because its
capacity is one.

Let `c_t` denote the top-cell indicator, (H) the cells whose upper
endpoint exceeds 426, and (P_i) the candidate partner cells for a
target cell (i) with no possible fixed-anchor partner. The sparse row

    c_i + c_t - sum_{j in H} c_j - sum_{j in P_i} c_j <= 1

enforces the required partner when the conditions hold, and is redundant
otherwise. A fixed anchor uses the same row with `c_i=1`. The exact
prior vector occupies an isolated magnitude 82 (cell 40), and violates
its row. The generated cut list contains 322 necessary rows.

One bounded solver call on the **2,025-row** extension yielded a different
vector, independently checked against all 560 bounds and every integer
row. The new vector uses a top cell at 382, not at 426. It is **not** a
construction of weights. No duty, orientation, or lower-bound case is
excluded, and no new Lean proof is claimed. A natural next batch is
to generate the same cut family across the possible highest cells.

## Exact replay, without an optimizer

Download and unpack the pinned prior replay tarball, then:

```sh
sha256sum -c SHA256SUMS
(cd PATH_TO_PRIOR_REPLAY/nine149-wide-singleton-sieve-pilot && python3 build.py prepare)
python3 replay.py PATH_TO_PRIOR_REPLAY new-output --check-result output/result.json
cmp new-output/cuts.json output/cuts.json
```

The checker pins the exact prior model/source hashes and uses rational
interval arithmetic; it separately verifies the stored extended vector.
