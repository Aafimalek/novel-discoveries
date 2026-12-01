# An exact replay of Heule’s 510-vertex unit-distance graph

## Abstract

We verify the chromatic number of the 510-vertex unit-distance example archived by Marijn Heule. Exact arithmetic in a three-radical field recovers 2,504 unit pairs. Lean checks a packed five-colouring witness and verifies a four-colour refutation by replaying 41,633 reverse-unit-propagation steps against the exact ordered encoding. Lean also verifies the real metric identity for every listed edge.

## Exact finite graph

Use the coordinates in [`vtx/510.vtx`](https://github.com/marijnheule/CNP-SAT/blob/bb414955a6ef5f49f7df2b245b1e778aa67c068a/vtx/510.vtx) at the pinned CNP-SAT revision. Each coordinate is represented by eight integers over 96, in the basis

\[
  1,\quad \sqrt3,\quad \sqrt5,\quad \sqrt{15},\quad
  \sqrt{11},\quad \sqrt{33},\quad \sqrt{55},\quad \sqrt{165}.
\]

The three prime square classes are independent over the rationals. The multiquadratic basis theorem therefore makes coefficient comparison exact. For masks \(a,b\) of the three primes, write \(r_a\) for the product of the selected primes. Then \(\sqrt{r_a}\sqrt{r_b}=r_{a\cap b}\sqrt{r_{a\triangle b}}\). For each pair of points, the integer numerator of the scalar coefficient of the squared distance is a sum of squares weighted by \(r_a\). It must equal \(96^2\). The other seven numerator coefficients must all vanish.

The exact scan finds 510 distinct points, evaluates all 129,795 unordered pairs, and finds 2,555 scalar candidates. Of these, 2,504 pass every coefficient test. They give the same unordered pairs as the pinned edge file. The independent five-colouring check uses every such pair, with class sizes 113, 107, 109, 95, and 86. The witness is included beside the checker. [Exact scan receipt](exact-geometry.log) · [Colouring witness](g510-colours5.json)

## Four-colour contradiction

For each vertex \(v\) and colour \(c\) in \(\{0,1,2,3\}\), introduce a Boolean variable with index \(4v+c+1\). There is one positive clause at each vertex, four negative clauses per edge, and one unit clause for each fixed vertex-colour pair on the triangle \((0,3,4)\). The triangle vertices receive the fixed colours 0, 1, and 2. Any proper colouring can be relabelled to satisfy these three units. Conversely, a satisfying valuation supplies at least one available colour per vertex and no edge has a colour available at both endpoints. Selecting one available colour at every vertex gives a proper colouring. The resulting 10,529 ordered clauses match the archived solver input byte for byte. [Encoding and symmetry audit](raw-bridge-symmetry-audit.log)

A refutation checker starts with those ordered clauses. To verify an addition, it assumes all literals of the target clause false, then processes its numbered positive hints. A hinted clause with one remaining literal forces that literal and adds the falsification of its complement to the local assumptions. A hinted clause with zero remaining literals gives a contradiction. Any valuation of the retained clauses thus satisfies the addition. Deletions only remove available hints. The empty-clause addition proves unsatisfiability. The standard-library Python recheck reads all 41,633 additions and 2,302,997 hints and reaches empty clause 80607. The archived DRAT and LRAT also passed two external checkers. [Python replay receipt](preprint-offline-replay.log) · [External checker receipt](../six-chromatic-search/calibration-510/calibration.log)

These exact checks give chromatic number five for this finite graph. The example is Heule’s. The separate 2026 result ruling out a five-colouring of the unrestricted plane gives the stronger plane lower bound of six. The contribution here is reproducible certificate verification for a finite benchmark. [Heule’s graph archive](https://github.com/marijnheule/CNP-SAT/tree/bb414955a6ef5f49f7df2b245b1e778aa67c068a) · [OpenAI’s plane result](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026)

## Lean evidence

The checked theorem `HN.G510.real_edges_unit` proves the real squared-distance identity for all 2,504 listed edges. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The generic theorem `HN.ColourCNF.colourFmla_sat` has also passed a strict build. The concrete solver-input bridge has now checked all 32 bands and their aggregate, covering every one of the 10,529 ordered clauses. The aggregate `HN.G510.RawBridge.core_subsumed` uses only the standard three axioms. [Real metric audit](real-edges-audit.log) · [Lean CNF semantics audit](colourcnf-strict.log) · [Complete solver-input receipt](raw-bridge-complete.log)

The checked theorem `HN.G510.no_four_colouring_via_raw` instantiates the coverage and refutation premises, ruling out every four-colouring of the exact finite graph. The checked `HN.G510.no_four_colour_plane_of_graph` transfers such a finite obstruction to the real plane. Both audits report `propext`, `Classical.choice`, and `Quot.sound`. Lean checks the combined theorem `HN.G510.unit_distance_plane_requires_five`. It rules out a colouring `ℝ × ℝ → Fin 4` that assigns different colours to every pair with squared distance one. The lighter proof constructs roots using the least-upper-bound property of the reals, then certifies edges by exact tower arithmetic. The final theorem uses only the same three axioms. [Strict plane theorem receipt](g510-light-plane.log)

The strict LRAT replay checked all eleven input shards and all 52 bands of the pinned trace. The terminal theorem `HN.G510.coreUnsat` certifies the empty clause at ID 80,607 after 41,633 additions. Its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. [Complete kernel refutation](kernel-through80607.log)

The strict array-based witness reached the 150-second timeout. A base-eight encoding stores the same colours in a natural number. The packed generator checks that all 510 digits reproduce the input, and the kernel checks all edge constraints with this lookup. `HN.G510.chromatic_five_witness` combines the five-colouring witness and the finite no-four-colouring theorem. It depends only on `propext`, `Classical.choice` and `Quot.sound`. [Packed witness and finite composition receipt](chromatic-five-strict.log)

## Reproduction

Follow the [input preparation](README.md#reproduce) and [LRAT conversion](README.md#recheck-the-colouring-bounds) to obtain both pinned proof inputs. With Python 3.14.4, the independent refutation replay needs no solver and no Lean binary.

```sh
python3 -B check_g510_rup.py "$INPUTS/g510-4.cnf" "$INPUTS/g510-4.lrat"
python3 -B colour_five.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --colours g510-colours5.json
```

For the strict Lean continuation, use Lean 4.36.0 and pinned Mathlib as in the [replay instructions](README.md#strict-linux-lean-replay-on-the-windows-host). The conditional graph theorem depends only on the base module and can run first. On the shared host, complete each command serially, with the memory guard active.

```sh
bash replay_raw_final.sh --plan "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE" "$OVERLAY"
bash replay_raw_bridge.sh "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE" G510GraphBridge
bash replay_raw_bridge.sh "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE" G510RawBand{02..06}
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" proof 1
bash replay_raw_bridge.sh "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE"
bash build-linux.sh "$LEAN_BIN" "$INPUTS/g510-4.lrat" "$FORMULA_BUILD" proof 52
bash replay_raw_final.sh "$LEAN_BIN" "$FORMULA_BUILD" "$BRIDGE" "$OVERLAY"
```

The plan is read-only. It verifies the staged sources and compiled receipts. Both the 35 coverage receipts and the 65 LRAT receipts now pass. The metric transfer builds in the separate overlay. The combined plane theorem in `G510RawFinal.lean` passed with the strict flags and a peak resident set of 2,383,856 KiB. A second fresh run hit the interpreter cap during the final import. [Strict plane theorem receipt](g510-light-plane.log)

To reproduce the finite result, build `G510FiniteLower` with the formula and coverage objects on `LEAN_PATH`. Generate and build `G510FiveColourPacked` in a fresh build directory, then put both theorem objects on `LEAN_PATH` for `G510ChromaticFive`. Run the host memory guard before each Lean call and use the `-j1 -M2450 -DwarningAsError=true` flags recorded in the receipt.

```sh
python3 -B stage_g510_five_colours.py g510-colours5.json "$FORMULA_BUILD" \
  "$WITNESS_BUILD/G510FiveColourPacked.lean" --packed
```
