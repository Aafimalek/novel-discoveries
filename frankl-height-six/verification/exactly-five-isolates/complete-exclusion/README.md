# Frankl height six: exactly five isolates excluded

The written argument rules out exactly five isolated points in a weak ground-minimal height-six counterexample. This is one structural case, not a proof of the full height-six problem.

| Number of forcing sources | Exclusion |
| --- | --- |
| Zero | The ground has five points, so the 12-element theorem applies after adjoining the empty set. |
| One | The [trace census and two profile exclusions](../../one-source-five-isolates/exclude-twenty-nine-trace/README.md) close this branch. |
| At least two | The [deficit bound and four-block exclusion](../analytic-deficit-and-four-block/README.md), the [triple-block exclusion](../exclude-triple-blocks/README.md), and the final [all-pair exclusion](EXCLUDE-ALL-PAIRS.md) exhaust the block designs. |

The final proof augments the anchor-pair witness count with proper subsets of exterior pair maxima that omit two exact stars and some isolates. It then combines those with one-star witnesses. This is a written witness injection with an independent audit. The small-ground dependency is [Vučković and Živković’s 12-element theorem](https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf); the final proof does not require a separate FC theorem.

## Separate six-isolate result

The [audited extension](SIX-ISOLATE-UNARY-ALL-PAIRS.md) also excludes any all-pair design with exactly six isolates and at least two forcing sources, **when all stars are unary**. The six-isolate case with nonunary stars or other designs remains outside this result.

## Lean status

`AllPairCounts.lean` verifies the arithmetic of the transfer from both-containing to both-avoiding sets, the pure-isolate representative count, and the successive numerical bootstraps, with a separate dense-pair arithmetic lemma for the six-isolate boundary. The construction and disjointness of the two-star witnesses, the imported small-ground theorem, and the full exactly-five-isolate synthesis are not end-to-end Lean-checked.

```sh
sha256sum -c SHA256SUMS
# Pinned Lean 4.36.0 with the Mathlib module paths configured:
lean -j1 -M2500 -DwarningAsError=true -o AllPairCounts.olean AllPairCounts.lean
```
