# Order 17: reductions and partial certificate replay

Companion to the proof in the parent directory. Order 18 is excluded in
Lean, and order 16 is witnessed in Lean. The
[completed computational ledger](leanpass/README.md) excludes order 17
using the written reductions and checked SAT certificates. The text below
describes the reductions and earlier batches of the ledger. The Lean
reduction [`order17_ledger_sat`](../Order17Ledger.lean) now formalizes
every step below, and [`Upper16.lean`](profile/Upper16.lean) combines it
with kernel replays of all 299 refutations to exclude order 17.

## Degree profile

Count one route for every arc and every directed two-path. A route covers
the unordered pair of its endpoints. A vertex of degree d is an endpoint
of at most 5d routes: each incident arc itself counts once and can
continue through its other endpoint in at most four ways. Thus each
vertex of an order-17 clique has degree 4 or 5.

If x vertices have degree 4 then parity of the degree sum makes x odd.
The route count is at most (85−x)/2 + 4x + 6(17−x) = (289−5x)/2,
and must be at least 136. Hence x=1 or 3. If x=3, at most one route can
be lost relative to the maximum 137. Every degree-5 vertex therefore has
semidegrees 2 and 3 (the next split loses two routes), and all but at
most one degree-4 vertex have semidegrees 2 and 2. Each degree-4
vertex must have exactly three continuations on each incident arc,
since four arcs and at most twelve two-paths must reach sixteen other
vertices. Two degree-4 vertices cannot be adjacent: at least one is
balanced, and cannot supply three continuations to the other. Nor can
they be joined by a directed two-path: its middle vertex would need
both semidegrees at least three. This contradicts the clique property.
Consequently there is one degree-4 vertex and 42 arcs.

Let a be the outdegree of that vertex, b the number of degree-5
vertices with split 1/4 or 4/1, and c the number with split 0/5 or 5/0.
The exact total number of routes in excess of 136 is
6−(a−2)²−2b−6c.

### No sources or sinks

Consider a source with d successors, and suppose its sixteen endpoint
pairs have unique routes. Its successor set B is independent; an arc
within B would duplicate a direct route from the source. Each outside
vertex other than the source receives exactly one arc from B. A pair in
B must have a two-path via an outside vertex, and each arc from outside
into B supplies at most one such two-path. There can be at most
5d−d−(16−d)=5d−16 such arcs, below the number d(d−1)/2 of pairs in B
for d=4 and 5. The assumption of endpoint uniqueness holds for a
degree-5 source: c≥1 forces zero global excess. For a degree-4
source with b≥1 it also follows from zero global excess. In the
remaining degree-4 source case all its neighbors have outdegree at most
three, so four arcs and at most twelve two-paths cover sixteen pairs;
again each is unique. Reversing the orientation gives the sink argument.

## Anchor census

Label the unique degree-4 vertex 0 and its four neighbors 1,2,3,4.
Reverse all arcs if necessary so 0 has a∈{1,2} outneighbors, labeled
first. A continuation through neighbor i follows an outgoing arc of i
if 0→i, or an incoming arc of i if i→0. Each exterior vertex has
a nonempty four-bit mask recording the neighbors through which it is
reached. Record the directed edges within the four neighbors and the
sorted multiset of twelve masks. Quotient by permutations within the
two sides, selecting lexicographically least internal arcs and then masks.
If d_i is the number of continuations through i, it is between 1 and
4. The excess of routes incident with 0 is ∑d_i−12, and cannot exceed
6−(a−2)²−2#{i:d_i∈{1,4}}. The other semidegree at i must also
allow all its already specified opposite-direction arcs. These necessary
conditions leave 58 cases for a=1 and 195 for a=2. Every possible
order-17 clique appears in that list, but a case is only a partial
description, not a candidate clique.

## Reproduce

From this directory, use Python 3.10+:

```sh
python audit_cases.py
python replay_up.py
```

The first independently enumerates the anchor patterns, placing masks
before arcs, and compares the exact sets. The second produces and
replays unit-propagation refutations of 147 formulas. To verify those
with an external LRAT checker, use `python replay_up.py --out /tmp/oc17`
and apply `lrat-check` to each same-stem CNF/LRAT pair. The Tseitin
translation is in `rawcnf.py` and the input generator in `solve.py`.
Each formula requires the exact degree profile, no opposed arcs,
coverage of every pair, the pinned pattern, and the semidegree budget.
Vertices with identical masks can be sorted by outdegree. This symmetry
does not change the existence of a completion.

A further 37 original formulas in `checked-search-cases.txt` were
refuted and independently replayed using deletion-free LRAT.
From this directory (Linux with libz3.so.4), set the two checker
executable paths and replace the first `read` with any row if desired:

```sh
replay="$PWD"
read -r a i < checked-search-cases.txt
cd "$(mktemp -d)"
PYTHONPATH="$replay" python -c 'from cases import cases; from solve import make; import sys; a,i=map(int,sys.argv[1:]); print(make(a,list(cases(a))[i],16000),end="")' "$a" "$i" > case.smt2
python "$replay/export_drat.py" case.smt2
python "$replay/decode_z3_drat.py" case-pure
"$REDERIVE_RUP" case-pure.input.cnf case-pure.learned.cnf case-pure.lrat
"$LRAT_CHECK" case-pure.input.cnf case-pure.lrat
```

The decoder matches the solver's initial CNF to the generated input
before separating its proof additions. The rederiver source
is in this repository's Euler verification directory
(`order17-lean-c14-archived-first627/rederive-rup.cpp`).
Solver version and time budget may affect proof generation; only a
successfully replayed certificate counts. The checked ID list is an audit
record, not a proof by itself. This is 184 directly replayed base
formulas. The end-to-end formal bridge and the remaining cases were
completed later; see the [final audit](profile/Upper16.audit.txt).
