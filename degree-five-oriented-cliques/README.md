# The maximum order of a degree-five oriented clique is 16

**Lean proves that every oriented clique of maximum total degree at most five has at most 16 vertices.** The [published 16-vertex example](Lower.lean) attains the bound. The theorem [`maximum16`](order17/profile/Upper16.lean) combines the two results. The general oriented chromatic number is a separate question.

The previous bounds are Corollary 25 of Dybizbański, Ochem, Pinlou and Szepietowski, *Oriented cliques and colorings of graphs with low maximum degree*, Discrete Mathematics 343 (2020), 111829 ([DOI](https://doi.org/10.1016/j.disc.2020.111829), [full text](https://www.lirmm.fr/~pinlou/pdf/dops20.pdf)). The oriented-colouring reference page maintained by Éric Sopena also reports the range 16–18.

The [manuscript](degree-five-oriented-cliques.tex) ([PDF](https://zenodo.org/records/25209640/files/degree-five-oriented-cliques.pdf?download=1), [Zenodo DOI](https://doi.org/10.5281/zenodo.25209640)) presents both exclusions.

The [first proof](paper.md) rules out order 18. Equality at 18 forces every pair to be reached exactly once. A weighted double count then splits the vertices into two directed 9-cycles. Their cross-arcs must satisfy two incompatible requirements.

To exclude order 17, [`order17_ledger_sat`](Order17Ledger.lean) proves that any candidate falls under one of 253 cases and yields a satisfying assignment for at least one of 299 generated CNFs. [`Upper16.lean`](order17/profile/Upper16.lean) combines the 299 indexed refutations with this reduction. The [axiom audit](order17/profile/Upper16.audit.txt) for `DegreeFiveOClique.upper16` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Follow the [full replay instructions](order17/profile/README.md) to regenerate the certificates, build the indexed Lean proofs and check the final theorem with Lean 4.19.0. The generated modules occupy about 355 GB unpacked and are outside the default Lake build. The [computational ledger](order17/leanpass/README.md) records the earlier certificate checks.

For a smaller check of the project modules, the order-18 exclusion, the witness and selected certificate proofs, install Elan and run `bash replay.sh`.

Research note and formalization prepared with OpenAI assistance at Aafi Khan Malek's direction. The order-16 example and the previous upper bound are due to the authors cited above. This repository result has not undergone independent peer review.
