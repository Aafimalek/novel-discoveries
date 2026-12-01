# Witness-aware restriction game for the normalized Singer shared list

This note strengthens the [fanout-deletion argument](peeling-proof.md) by
using the witness pair. The restriction game there has value 9 and cannot
exceed 9 ([minimax-game.md](minimax-game.md)). Two witness-aware rules change
the terminal and near-terminal values. The circuit argument below is
written mathematics. Its Boolean core is kernel-checked in
[RootMerge.lean](RootMerge.lean). The game values are computed by two
programs and the logs record the results. This is a scoped circuit
synthesis bound, not a statement about P versus NP.

Status labels: **written** (sections 1–4), **kernel-checked** (the lemmas
named in each section), **computed** (section 5).

## 1. Potential

Let C be a shared circuit of g gates with outputs f1 and f2. Output fi
accepts the witness quadrangle Wi and rejects W(3−i), both reduced as in
[replay.py](replay.py). Both outputs accept the 45 retained incidences, and
they never both accept a reduced quadrangle. Let F = f1 ∧ f2. As in
[peeling-proof.md](peeling-proof.md), the true-pair graph of F is the
incidence graph G on 24 active variables. F rejects the empty input and
every singleton.

For a restriction ρ setting some variables to 0, normalize C as in the
peeling proof: propagate constants, bypass unary gates and gates with equal
arguments, and keep only the union U of the cones of the two output nodes
o1 and o2. Neither output becomes constant. Each fi rejects the empty
input, since fi rejects W(3−i) and is monotone. F restricted to ρ also
has a true pair whenever the remaining graph has an edge. Form U+ by adding
one vertex R with an edge from o1 and an edge from o2. If o1 = o2, these
are two parallel edges. Let Ψ(ρ) be the cycle rank e − v + c of U+.

* Initially Ψ = E − V + 2 with E = 2g′ edges and V = g′ + m′ vertices
  for the g′ ≤ g used gates and m′ ≥ 24 sources, so g ≥ Ψ + 22.
* Further 0-restrictions never increase Ψ. Each normalization step is an
  edge or vertex deletion, a nonloop contraction, or the removal of a
  parallel edge. R itself is never simplified. Cycle rank is minor-monotone.
* If o1 ≠ o2 (**unmerged**), U+ is the normalized circuit for F with root
  gate R = AND(o1, o2), and Ψ is its surplus. If o1 = o2 (**merged**),
  then Ψ = surplus(cone of o1) + 1.

In both cases the forced-fanout move of the peeling proof applies to the
single-output circuit computing F. In the merged case that circuit is the
cone of o1. A fanout vertex H with no fanout ancestor differs from the root,
and deleting its tree cone lowers Ψ by d − 1 ≥ 1. Therefore every charged
move lowers Ψ by at least one, exactly as before, and every free restriction
to a connected induced subgraph leaves Ψ no larger.

## 2. Terminal stars (kernel-checked core: `star_root_split`, `witness_compatible`)

Let the remaining graph be a star with centre x and leaf set Y, |Y| ≥ 1,
and write τi = Wi ∩ V for the restricted witnesses. If Ψ = 0, the circuit is
unmerged, since merged gives Ψ ≥ 1. It is also a read-once formula
AND(o1, o2) whose variables are exactly x and Y. Each such variable is
essential, and read-once monotone formulas contain only essential variables.
Each output oi rejects τ(3−i) by monotonicity. By `witness_compatible`,
either x ∉ τ2 and Y ∩ τ1 = ∅, or x ∉ τ1 and Y ∩ τ2 = ∅. A star that
satisfies neither condition, which we call **incompatible**, has Ψ ≥ 1.
Its worth is 1. Every other star, including a single vertex, has worth 0.

## 3. One-fanout states (kernel-checked core: `or_char`, `one_fanout_witness`)

Let the remaining graph s be connected, not a star, and suppose Ψ = 1. Merged
is impossible, because then the cone of o1 would have surplus 0. It would
then be a read-once formula for a non-star, contrary to the read-once
obstruction. So the normalized circuit for F has root R = AND(o1, o2) and
exactly one vertex H of outdegree 2. Every other non-root vertex has
outdegree 1.

Let S be the input set of the tree cone of H and let T be the other inputs.
As in the peeling proof, S is a nonempty independent twin set. Every
singleton of S makes H true. H is read-once on S, so H = OR(S) by `or_char`.
All vertices of S have the same neighbourhood B. Replace H's cone by a
variable h. This gives formulas E1 = o1 and E2 = o2. Their variable sets are
T1 ∪ {h} and T2 ∪ {h}, where T1 and T2 partition T, since H is the only
shared vertex. Each Ei rejects the empty input.

* If h occurred in only one child, every true pair would join that child's
  variables to the other child's variables. The pairs inside one side are
  rejected (`and_rejects_off`). The true pairs then form a rectangle. The
  graph with S collapsed to h would be complete bipartite, hence a star, and
  s would be a star as well. So h occurs once in each child.
* No true pair lies inside T1 or inside T2. The T1–T2 pairs are exactly
  A1 × A2, where Ai = {u ∈ Ti : Ei(u) = 1}. Since h is a rejected singleton,
  exactly one of E1(h), E2(h) is true, because h has neighbours. Up to swapping
  the outputs, E2(h) = 1, and then B ⊆ T1. By connectivity T2 = A2 and
  T1 = A1 ∪ B. Both A1 and A2 are nonempty, since s is not a star.
* Therefore s − S is the complete bipartite graph K(A1, A2) together with the
  isolated vertices C = B ∖ A1, and A1 lies on the side of B.
* E2 is read-once and accepts each of its singletons, so E2 = OR(A2 ∪ {h}).
  E1 accepts each singleton of A1 and each pair {h, c} for c ∈ C.

Output o2 rejects τ1 and o1 rejects τ2, after substituting h = OR(S).
`one_fanout_witness` then gives: τ1 ∩ (A2 ∪ S) = ∅, τ2 ∩ A1 = ∅, and τ2 does
not meet both S and C. The swapped orientation exchanges τ1 and τ2. If no
twin set S and no orientation pass these tests, then Ψ ≥ 2 at s.

## 4. The game and the transfer

For connected induced subgraphs s of G define

* value(s) = worth(s) when s is a star;
* otherwise value(s) = max(2·[no compatible one-fanout decomposition],
  min over forced S of 1 + max over prover responses of valueFree(r));
* valueFree(s) = the maximum of value(H) over connected induced subgraphs H of s.

The forced moves and prover responses are those of `minimax_peel.cpp`
`free` mode. A forced move deletes one vertex, or at least two leaves
sharing a neighbour. The prover may extend the deletion inside that leaf class,
keep any component, and restrict freely. By strong induction on Ψ, sections
1–3 give Ψ(ρ) ≥ valueFree(s) for every restriction ρ with connected
true-pair graph s. The abstract induction is `potential_budget`
(kernel-checked). Hence g ≥ 22 + valueFree(G).

## 5. Computation

Three programs compute the game. Each has its own implementation of the
star worth and the one-fanout test.

* `witness_game.cpp` is a direct memoized minimax over all 2^24 vertex sets.
  Its `control` mode reproduces the witness-free value 9 of `minimax_peel.cpp`.
* `witness_fast.cpp` computes the witness-free game once. It then uses the
  bracket value0 ≤ value ≤ value0 + 1, which holds by induction because the
  added worth is at most one unit.
* `witness_check.cpp` decides valueFree(G) ≥ K by memoized AND/OR search,
  with no bracket and no exact values.

| Rule set | Program | Orbits | Values |
|---|---|---|---|
| witness-free (control) | `witness_game control` | 0 | 9 |
| witness-free | `witness_fast` (shared part) | — | 9 |
| star worth only | `witness_game`, `witness_fast` | 0–3 | 10, 10, 9, 9 (programs agree) |
| star worth only | `witness_fast` | 0–133 (run stopped) | 9 on 113 orbits, 10 on 21 |
| star worth + one-fanout | `witness_fast psi1` | all 318 | 10 on every orbit |
| star worth + one-fanout | `witness_game psi1` | 0–3, 50, 150, 250, 317 | 10 on every orbit |
| star worth + one-fanout | `witness_check 10` | all 318 | ≥ 10 on every orbit |
| star worth + one-fanout | `witness_check 11` | 0–3 | < 11 on every orbit |

Therefore valueFree(G) = 10 for every witness orbit (computed). By
section 4, every qualifying shared circuit has g ≥ 22 + 10 = **32 gates**
(written transfer, kernel-checked Boolean core). The star-worth rule alone
does not suffice: orbit 2 still has value 9. The one-fanout rule is needed.
The fast solver computes exact values, and they equal 10. So this rule set
cannot prove more than 32 gates. Reaching 56 needs further invariants.

### Replay

From this directory with GNU C++ 15.2 and Python 3, using a scratch
directory outside the repository:

```sh
python3 -c 'from replay import problem; print(*problem(0)[0], sep="\n")' > /tmp/w/edges.txt
python3 -c 'from replay import problem
for o in range(318): p=problem(o); print(o, *p[2])' > /tmp/w/witnesses.txt
for p in witness_game witness_fast witness_check; do
  g++ -std=c++20 -O3 -Wall -Wextra -Werror -o /tmp/w/$p $p.cpp; done
cat /tmp/w/edges.txt /tmp/w/witnesses.txt | /tmp/w/witness_fast psi1
cat /tmp/w/edges.txt /tmp/w/witnesses.txt | /tmp/w/witness_check 10
head -4 /tmp/w/witnesses.txt | cat /tmp/w/edges.txt - | /tmp/w/witness_game psi1
```

`witness-game.log` records the hashes, commands, times and full outputs.
