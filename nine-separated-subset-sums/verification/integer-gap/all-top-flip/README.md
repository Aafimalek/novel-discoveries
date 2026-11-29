# First-weight flip across every possible top in the ID0/m=9 duty

This extends the [single-top test](../first-weight-flip/README.md). It rules out two candidate occupancy profiles; it does not rule out the duty or change either bound for nine weights. This is exact integer and rational replay, not Lean.

The nine fixed anchors include the central maximum S6 in [433,438]. The maximum of the remaining fixed anchor values lies in [313,318]. For every actual occupancy, use one deterministic top indicator: the sentinel if all occupied anonymous upper endpoints are at most 318, or the occupied cell with greatest (upper endpoint, index). This chooses a bounding cell, not necessarily the one realizing the actual maximum. The largest noncentral magnitude M is between the maximum fixed-anchor lower bound and the chosen top's lower bound, taking the larger of those two lower bounds; its upper bound is the larger of 318 and the chosen upper endpoint. In the sentinel case use [313,318]. The replay selects among all 58 modes after using the prior model's exact mass-zero rows.

Since M=S6−2x1, this bounds δ=2x1. As in the earlier proof, flipping the smallest first-six weight induces a fixed-point-free involution on complementary sign-pattern pairs, hence a perfect matching of their 32 distinct absolute values. Every actual matched pair has either difference δ in absolute value or sum δ. The rows use closed outward interval hulls, so not finding a possible partner disproves occupancy, but finding one does not prove it. A binary mode indicator activates the row only for its selected top; occupied cells above it are prohibited. For each active anonymous cell without a possible fixed-anchor partner, its occupancy and the mode indicator together imply that at least one possible anonymous partner is occupied. A fixed anchor has occupancy one. This gives 116 selector rows and 6,897 partner rows over the prior 1,703 rows. The previously saved candidate at 382 violates nine of the partner rows.

One bounded optimization run gives an exactly replayed feasible vector for all 8,716 rows and 618 bounds. Its top is [338,338], so one common δ must lie in [95,100]. The exact companion check constructs the interval of possible δ values for every candidate pair. Its compatibility graph is constant on each open interval between endpoints; the endpoints themselves are checked separately. All 11 representatives have an isolated vertex. Thus this newer vector also cannot be realized, even though it passes the separate partner rows. No actual nine-weight construction or improvement to the verified 149–161 bounds follows. The next model can refine the top selector by a shared δ interval.

## Reproduce without an optimizer

As in the [single-top replay](../first-weight-flip/README.md), unpack the pinned singleton-sieve archive and run its prepare command. Use the earlier `output/result.json` from the single-top archive as the second argument.

```sh
sha256sum -c SHA256SUMS
python3 replay.py PATH_TO_PRIOR_REPLAY PATH_TO_EARLIER_RESULT OUT --candidate checked/candidate.json
cmp OUT/summary.json replayed/summary.json
cmp OUT/mode-intervals.json replayed/mode-intervals.json
```
