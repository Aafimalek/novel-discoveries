# A 31-gate lower bound for the normalized Singer shared list

In the [normalized instance](README.md), every qualifying shared circuit
with two outputs has at least **31** gates, for each of the 318 witness
orbits. The proof uses the exact true-pair graph and the finite restriction
game below. The graph-to-circuit simulation is written mathematics. Lean
checks its Boolean interface, edge-count charging and abstract iteration
lemmas. The assigned 56-gate bound remains open.

## Circuit normalization and surplus

The conjunction $F$ of the two required outputs costs at most one extra
AND gate. Set the erased variables to false. Because both outputs accept
each retained incidence and cannot both accept any reduced quadrangle,
the [pair check](check_read_twice.py) gives exactly the incidence edges as
the true pairs of $F$. It also gives false on the empty assignment and
on each singleton. These statements persist on all induced restrictions
obtained by fixing variables to false.

Simplify constants, unary operations and duplicate input wires, then
keep only the part feeding the output. Consider the resulting circuit as
a directed acyclic graph with edges from arguments to gates. For a
restriction with connected true-pair graph on at least two vertices,
every remaining variable is essential, since adding it to a neighboring
singleton changes the answer. Thus the circuit has exactly $m$ source
vertices for the $m$ remaining variables. If it has $g$ binary gates,
its underlying connected graph has $2g$ edges and $m+g$ vertices. Its
cycle rank is $g-m+1$. Equivalently, this is the sum of outdegree minus
one over the non-output vertices. We call it the surplus.

Setting more variables to false cannot increase the cycle rank. Delete
the source vertices being set to false. Affected AND gates become false
and are deleted. An affected OR gate with one surviving parent is
bypassed by contracting the edge from that parent. Remove unused
vertices and any duplicated wires. The output cone after these operations
is a graph minor of the graph left by the initial deletions. For an
undirected graph with $e$ edges, $v$ vertices and $c$ components, the
quantity $e-v+c$ is nonincreasing under edge deletion and is preserved
under nonloop contraction before removing any resulting loops or parallel
edges. This proves the required monotonicity, including restrictions
where simplifying one gate removes further irrelevant inputs.

## The move forced by a fanout

Suppose the true-pair graph on the current variables is connected, is
bipartite, has no 4-cycle and is incomplete bipartite. Zero surplus is
impossible by the [read-once obstruction](one-fanout-proof.md#read-once-formulas).
Indeed every non-output vertex would have outdegree one, giving a
read-once formula computing the same restricted function.

Choose a fanout vertex $H$ having no fanout ancestor. Every proper
ancestor of $H$ has outdegree one, and the ancestors together with $H$
form a rooted tree. Let $S$ be its input set and let $T$ be the remaining
input set. Both sets are nonempty. If $T$ were empty, the first exterior
gate topologically could read only $H$, contrary to the removal of
repeated arguments. All information from $S$ enters exterior gates via
the one bit at $H$.

For $x\in S$, let $A$ record whether its singleton makes $H$ true. For
$y\in T$, let $B$ record whether the final output accepts with $H$ set
true and just $y$ set true in $T$. An edge across the cut is exactly a
pair in $A\times B$. If $H$ is false with that $y$ in $T$, the output is
the rejected singleton on $y$. Connectedness makes this rectangle
nonempty, so there is at least one singleton in $S$ that makes $H$
true. With every variable of $T$ false, the exterior rejects both
values of $H$: false is the empty test and true is the rejected
singleton just chosen. Therefore $S$ is independent in the true-pair
graph. Connectedness then gives every vertex of $S$ an outside neighbor,
so $A=S$. If $|S|\ge2$, the no-4-cycle condition forces $|B|=1$.
Consequently $S$ is either a single vertex or a subset of the current
leaves sharing one neighbor.

Set the variables of $S$ to false. Write $v$ for the number of vertices
of the cone of $H$ and $d\ge2$ for the outdegree of $H$. Its removal deletes
$v-1$ internal edges and $d$ exterior edges. The exterior remains
connected, since a path from any exterior vertex to the output stays
outside the removed ancestor cone. Thus its cycle rank has decreased by
exactly $d-1$. Later simplifications cannot increase it. When $S$ was a
subset of an equal-neighbor leaf class, we may set the other leaves in
that class to false as well. If the surviving graph is disconnected,
set all variables outside a largest connected component to false.
Both of these further restrictions are uncharged.

## Finite restriction game and the lower bound

Start from the retained graph on 24 vertices. Allow deletion of any one
vertex or of a full class of at least two leaves sharing their sole
neighbor in the current graph. After each move keep a largest connected
component. If there is a tie, keep the component with the smallest
variable index. These rules cover the restriction constructed above.
Any move from a nonterminal state consumes at least one unit of
circuit surplus. A terminal state is a star, including a single vertex.
For a connected bipartite graph without a 4-cycle, complete bipartite
is equivalent to being a star. The proof therefore implies that an
initial circuit of surplus $q$ gives a path to a star of length at
most $q$.

The exact breadth-first replay finds no star in depths 0 through 8.
The first stars appear at depth 9. The independent verifier takes the
45 incidence masks from the existing Singer geometry replay and uses
depth-limited recursion, without using the breadth-first layers or
their counts. It checks the negative depth-8 and positive depth-9
results. Thus the surplus of the conjunction is at least 9, so the
conjunction needs at least $24-1+9=32$ gates. Removing the one added gate
gives the claimed 31-gate bound for the shared list.

The normalized flag, gate semantics, acceptance conditions and
quadrangle rejection checks are the same for every witness orbit.
The bound applies to this scoped synthesis problem.

## Replay

From this directory, with GNU C++ 15.2 and Python 3.13, use a scratch
directory outside the repository for binaries:

```sh
python3 check_read_twice.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror peel.cpp -o /tmp/singer-peel
g++ -std=c++20 -O3 -Wall -Wextra -Werror verify_peel.cpp -o /tmp/singer-verify
timeout 120s /tmp/singer-peel 12
python3 -c 'from replay import problem; print(*problem(0)[0], sep="\n")' > /tmp/singer-edges.txt
timeout 120s /tmp/singer-verify 8 </tmp/singer-edges.txt
timeout 120s /tmp/singer-verify 9 </tmp/singer-edges.txt
```

Copy `OneFanout.lean` and `TwinLeafCut.lean` into a clean directory.
With Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, run:

```sh
export LEAN_PATH="$PWD"
lean -j1 -M500 -DwarningAsError=true -o OneFanout.olean OneFanout.lean
lean -j1 -M500 -DwarningAsError=true -o TwinLeafCut.olean TwinLeafCut.lean
```
