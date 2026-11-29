# Batched shared-delta matching cuts

**Exact finite audit of an occupancy relaxation, not a bound improvement.** In the same ID0/m=9 duty as the [previous cuts](../shared-delta-matching-cuts/README.md), separate each of the two saved occupancies over *all* atoms permitted by its selected top box. At every atom in this replay, the occupied induced compatibility graph had at least one odd component. Add the union-of-odd-components inequality plus the distinct nontrivial individual odd-component inequalities, omitting already available isolated-slot rows. The implementation also has a separating-barrier fallback for an even-component graph without a perfect matching, but it was not needed in these four occupancies.

To check a cut, reconstruct all possible outside neighbors from the compatible boxes. The row witness consists of pairwise disjoint, mutually anticomplete odd sets. For any perfect matching, each odd set needs either at least one absent slot or at least one occupied outside neighbor, with distinct outside neighbors for sets that remain intact. This proves the conditional row even when other occupancies have different connected components. Checking the witness and the integer coefficients is independent of a floating-point solver.

| Candidate top box | Chosen twice-δ | Odd components at that atom | Distinct added rows |
| --- | ---: | ---: | ---: |
| [342,346] (earlier) | 192 | 4 | 65 |
| [338,338] (earlier) | 200 | 2 | 30 |
| [374,374] (new) | 128 | 2 | 33 |
| [366,366] (new) | 144 | 6 | 34 |

The first new vector satisfied all base and 95 added rows; the second satisfied those and the first new vector's 33 added rows. The two new selected-atom odd-component sizes are (5,7) and (3,3,3,3,3,7), respectively. Independent matching enumeration rejected both on every compatible atom. The last 34 cuts were checked, not put through a third solve. No entire duty is excluded. The bounds remain 149–161, with no new Lean claim.

## Replay

Use the same extracted singleton-sieve input directory and all-top candidate from the [shared-delta setup](../shared-delta-support/README.md). The first seed is `../shared-delta-support/checked/result.json` (SHA-256 `e2e677e45e562956f1595f615d8c915418c7d6ff372651bcbc91257ba7f5a4e6`). Copy `../shared-delta-matching-cuts/candidate-after-cut-192.json` to `second/result.json` (SHA-256 `0a8144d66ce05e5915623535ebf32ecb73bcfdcac958a9d94d08bb44d9254387`). Use the exact seed order and basenames shown below.

    gzip -dc rounds.json.gz > rounds.json
    python3 replay.py PRIOR_REPLAY ALL_TOP_CANDIDATE verify \
      --seed ../shared-delta-support/checked/result.json \
      --seed second/result.json --audit rounds.json

Expected: `Exact replay verified 162 cut rows.` No solver is imported on the audit path. Replace `--audit rounds.json` with `--solve` to repeat the bounded two-round search, whose output may depend on optimizer version. SHA-256 of `rounds.json.gz` is `2411b3cad64e79c3994d90c948c52f10ff4c127b9ab067996d3d1573f24ecc84`.
