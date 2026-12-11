# A 17-vertex upper bound for degree-five oriented cliques

**Result.** No oriented clique of maximum total degree at most five has 18 or more vertices. The published example on 16 vertices still gives the lower bound. The maximum is therefore **16 or 17**. This settles attainability of the upper endpoint 18, not the remaining case at 17 or the general oriented chromatic number.

The previous bounds are Corollary 25 of Dybizbański, Ochem, Pinlou and Szepietowski, *Oriented cliques and colorings of graphs with low maximum degree*, Discrete Mathematics 343 (2020), 111829 ([DOI](https://doi.org/10.1016/j.disc.2020.111829), [full text](https://www.lirmm.fr/~pinlou/pdf/dops20.pdf)). The oriented-colouring reference page maintained by Éric Sopena also reports the range 16–18. We found no public resolution of the degree-five upper endpoint in the sources searched; that is not a claim that no one else is working on it.

[Read the proof](paper.md). Equality at 18 forces every pair to be reached exactly once. A weighted double count then splits the vertices into two directed 9-cycles. Their cross-arcs must satisfy two incompatible requirements.

[Order-17 follow-up](order17/leanpass/README.md): the written reduction and complete certificate ledger exclude order 17 by certified computation, giving an exact maximum of 16. The unrestricted Lean upper bound remains 17. Lean proves that every hypothetical order-17 example realizes a specific numbered row of the 253-case table and induces a satisfying assignment for its full base CNF. The strengthened branch reductions and the composition with the certificate ledger remain open.

## Replay

With Elan installed:

    bash replay.sh

The package pins Lean 4.19.0 and mathlib at the commit used for the local replay. The entry point is Main.lean. The result is a theorem about arbitrary finite vertex types, not a SAT encoding of a restricted graph family. Lower.lean reproduces the authors' order-16 example. The axiom audit lists only propext, Classical.choice, Quot.sound for both upper17 and known_lower16. The finite checks use kernel evaluation via decide.

Research note and formalization prepared with OpenAI assistance at Aafi Khan Malek's direction. The order-16 example and the previous upper bound are due to the authors cited above. This is a repository research result, not a journal acceptance or an independently reviewed release.
