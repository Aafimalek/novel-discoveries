# Shared Singer circuit synthesis and a 31-gate lower checkpoint

This uses the normalized flag (point 0, line 0) and the exact gate basis of NormalizeGap17744.lean and upstream revision 44678d135906cbc2060a55ec227b229b6dadd38f. Both outputs accept every one of the 45 retained incidences. Their hit families on all 234 reduced quadrangle profiles are disjoint. In each of the 318 witness cases, each output must accept its assigned quadrangle and reject the other.

## Written gate bound

The [witness-aware game](witness-merge-proof.md) raises the scoped bound to
**32 gates** for every one of the 318 witness orbits. It keeps the fanout
potential and adds two witness rules. An incompatible terminal star costs
one unit, and so does a non-star with no witness-compatible one-fanout
decomposition. Three programs compute the exact game value 10 on all 318
orbits: a fast exact solver, an independent threshold checker, and a direct
minimax on a sample. The Boolean core is kernel-checked in
`RootMerge.lean`. The circuit-to-game transfer is written mathematics. The
56-gate target remains open.

The [surplus-two restriction test](surplus-two.md) gives an exact local
improvement. One six-vertex induced path in orbit 0 requires augmented
surplus three under the restricted pair and witness-rejection semantics.
The previous game assigns it value two. An independently checked direct
gate-synthesis refutation corroborates the template enumeration. The
global 32-gate bound is unchanged.

The [fanout deletion argument](peeling-proof.md) raises the scoped
bound to 31 gates. Independent exact breadth-first and depth-limited
replays both find minimum depth nine for the induced pair-graph
restriction game. Its transfer uses a written graph-minor and
circuit argument, with four supporting Lean lemmas in
`TwinLeafCut.lean`. The scope is all 318 pinned witness orbits.

The [one-fanout argument](one-fanout-proof.md) proves that every shared list
in this normalized setting needs at least 24 gates. Its exact replay
checks that the conjunction's true pairs are exactly the retained
incidences. The verified graph stays connected under every vertex
deletion and has no 4-cycle. Lean checks the outdegree, Boolean interface
and rectangle lemmas in `OneFanout.lean`. The full circuit argument is
written mathematics. The 56-gate target remains open.

Run `python3 check_read_twice.py` and
`lean -j1 -M500 -DwarningAsError=true OneFanout.lean`. The logs record
the exact graph counts and the axiom audit.

### Read-once checkpoint

The conjunction of the two outputs can be computed with one extra gate on the shared list. The conjunction accepts every retained incidence and rejects every reduced quadrangle. Every active singleton occurs in a reduced quadrangle, so the conjunction rejects all of them. As every active variable occurs in a positive incidence, toggling that variable on its incident partner's singleton shows that all 24 active variables are essential.

A fan-in-two single-output cone with 24 distinct essential input vertices needs at least 23 gate vertices. Its underlying undirected graph is connected, so if it has g gates it has at least g+23 edges and at most 2g edges. If g=23 then equality forces a full binary tree with each active input exactly once, and no constant ports, duplicate edges or extraneous source vertices. To see that it is a formula, each vertex besides the output has at least one outgoing edge toward the output in the cone. Equality with vertex count minus one forces that outgoing edge to be unique. Interpret invalid upstream wire indices as a constant-false source when forming the cone.

The retained incidence graph is connected. If the formula root is OR, each child rejects all singletons and the all-zero input. Each accepted incidence pair must then lie entirely in one child. This contradicts connectivity, since both children contain active leaves. If the root is AND, accepting an incidence pair requires one leaf in each child. Connectivity then forces the children to be exactly the point and line classes of the bipartition, up to swapping. Each child accepts every singleton on its side, since every active leaf is incident to an opposite leaf. The root therefore accepts the nonincident pair point 1 and line 2. Some reduced quadrangle contains both, contradicting the conjunction's rejection and monotonicity.

Thus the conjunction needs at least 24 gates, giving at least 23 gates for the shared list. The finite geometric premises used above are checked by direct enumeration during replay. This bound is a written proof. The assigned 56-gate lower bound is open.

## Exact finite search formulation

The DIMACS encoder uses two sources per gate selected among earlier wires, one AND/OR selector per gate, one selected wire per output, and row-specific values and gate input bits. The same architecture variables are used for every row. The first 26 wires match Lean's input numbering, with the two erased variables fixed false. Upstream semantics assign false to out-of-range references, so wire 0 can replace them. Unary gates duplicate their wire. False constants can be replaced by wire 0; true constants can be propagated through AND/OR and eliminated, since each of the two outputs accepts some row and rejects another. These rewrites never increase size. Pad unused slots with OR gates reading wire 0 twice, and sort each pair of parent indices by commutativity. Thus the exactly-55 CNF is satisfiable exactly when the selected normalized witness case has a circuit of size at most 55. This equivalence is written mathematics.

The positive control builds the 56-gate incidence detector by factoring at each point, then adds one conjunction and OR extension for each witness. The reduced quadrangle supports are an antichain, so these two extensions hit distinct quadrangles and cannot both accept any reduced quadrangle. The direct replay builds a Boolean assignment from this circuit and checks every resulting clause.

On the hashed 55-gate orbit-zero input, a single-threaded proof-producing Kissat 4.0.4 run timed out at 60 seconds with exit 124 and no verdict. The input and partial trace hashes and the exact command are in `kissat-60s-replay.txt`. The trace is incomplete. The CaDiCaL command below uses a different solver.

Run from this directory:

    sha256sum -c SHA256SUMS
    python3 replay.py --orbit 0 --gates 55 --control
    python3 replay.py --orbit 0 --gates 55 --cnf orbit-000.cnf
    timeout 60s cadical orbit-000.cnf orbit-000.drat

If the bounded run produces an UNSAT trace, check it independently with drat-trim. A satisfiable result requires replay of the decoded pair of outputs directly on all rows.

The [six-vertex census](six-vertex-census.md) gives augmented surplus
at least three on every induced six-vertex path and six-cycle using
their pair graphs alone. In orbit 0 the witness test also gives this
rank bound on 480 subdivided-claw restrictions. The full 5,994-case
replay is a local result, with the global transfer still to be run.
