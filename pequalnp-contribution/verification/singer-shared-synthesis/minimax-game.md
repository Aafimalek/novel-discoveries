# The restriction-game method cannot exceed 31 gates

**Result (exact computation; negative, about the method).** The game in
[peeling-proof.md](peeling-proof.md) proves 31 gates because its value is 9. This holds unchanged
when the lower-bound prover is given every freedom the written argument actually allows:

| Mode | Circuit (adversary) chooses | Prover chooses | Value |
|---|---|---|---:|
| `fixed` (published rule, control) | single vertex or full leaf class | nothing (largest component) | 9 |
| `choice` | single vertex, or any ≥2-subset of a leaf class | extension inside the leaf class, then any component | 9 |
| `free` | same as `choice` | additionally any restriction to a connected induced subgraph, at any time | 9 |

The `free` mode is sound because setting variables to false never increases the surplus, and an induced
subgraph of the true-pair graph stays connected, bipartite and free of 4-cycles. Its value bounds
every argument of this form from above. Hence, on the orbit-0 graph, the method
**cannot** prove more than 24 − 1 + 9 − 1 = 31 gates. Reaching 56 needs a different
invariant than one charged unit of surplus per forced fanout. Candidates are charging the fanout degree d − 1 when
d ≥ 3, AND/OR-type-specific accounting, or a non-graph-minor potential.

The witness-dependent invariant in [witness-merge-proof.md](witness-merge-proof.md)
gets past this cap. It reaches game value 10, or 32 gates, on all 318 orbits.

`minimax_peel.cpp` solves value(G) = 0 for a star, else min over forced S of 1 + max over prover
responses, with memoisation over all 2^24 vertex subsets.

```sh
python3 -c 'from replay import problem; print(*problem(0)[0], sep="\n")' > singer-edges-orbit0.txt
g++ -std=c++20 -O3 -Wall -Wextra -Werror -o minimax minimax_peel.cpp
for m in fixed choice free; do ./minimax $m < singer-edges-orbit0.txt; done
```

`minimax-game.log` records the GCC 15.2.0 build, the hashes, and all three values (about 1–2 min each, 36 MB).
