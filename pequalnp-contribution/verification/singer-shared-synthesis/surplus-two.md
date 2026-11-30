# Exact surplus-two test on small connected restrictions

Let the current variables be exactly the vertices of a connected true-pair graph with at least one edge. The conjunction of the two outputs must be false on the empty input and every singleton and must agree with the graph on every pair. Each output must reject the other output's restricted witness. These are the same local semantics used in the [surplus-one witness argument](witness-merge-proof.md). Further acceptance on the full witness may be lost when variables are set to false.

**Claim.** For this local model, `surplus_two.py` decides whether the least possible root-augmented cycle rank is 0, 1, 2, or at least 3. The circuit reduction and exact enumeration below are written mathematics; only the reported replay instances have been run. This adds a local test for a restriction game. The global 32-gate bound from the previous game is unchanged here.

## Split the circuit at its fanouts

Simplify constants and repeated arguments inside the two output cones, then add the final AND root with one incoming edge from each output. The two edges can have the same source. All normalized vertices can reach the root. Therefore the augmented cycle rank is the sum of the excesses `outdegree − 1` over nonroot vertices. With rank two, there is either one fanout of degree three or two fanouts of degree two. The graph conditions make all remaining input variables essential.

Cut the outgoing edges of every fanout, replacing each cut edge with a distinct formal leaf position at its former consumer. Each remaining vertex has at most one outgoing edge. The components are rooted formula trees, one for the appended AND root and one rooted at each fanout. The leaves of these trees use pairwise disjoint original variables, together with the formal positions. In the replay, a repeated fanout signal occupies a separate leaf position for each edge, with equal Boolean values at those positions. A fanout rooted at an input has a one-leaf writer.

### A one-bit cut

Suppose a nonempty proper set of variables $S$ enters the rest of the circuit only as the single Boolean signal $h$. There is an edge of the connected true-pair graph across the cut. A cross edge $\{s,t\}$ forces $h(\{s\})=1$, since otherwise the pair is indistinguishable from the rejected singleton $\{t\}$. The empty assignment makes $h=0$. With every outside variable false, both values of $h$ therefore make the conjunction false: the empty test gives the zero value, and an accepted cross edge supplies a singleton inside $S$ with signal one. It follows that $S$ has no internal edge. Connectivity now gives every vertex of $S$ an outside neighbor, so every singleton of $S$ turns $h$ on. By monotonicity $h=\bigvee S$ on every assignment. The vertices of $S$ all have the same set of outside neighbors, since their singleton signals agree.

## Template list

For distinct outputs the main rooted formula has an AND root and two nonempty output trees. Each root-side tree can consist of one leaf. A first fanout, with no fanout ancestor, has a nonempty set of original input leaves in its writer tree. That set is proper: otherwise the first ordinary gate outside the writer would have only one available signal, contrary to the normalization of repeated arguments. If there were no such gate, the two output wires could only be the same writer. The one-bit cut shows the writer is exactly the OR of a nonempty independent twin set. Test all nonempty subsets of each equal-neighborhood class as possible writer supports.

- Rank zero and distinct outputs use only the original leaves in the main formula. Rank one uses two copies of an OR signal in place of its support.
- One fanout of degree three uses three copies of an OR signal in place of its support.
- Two incomparable fanouts of degree two have disjoint OR supports and two formal leaves for each signal in the main formula.
- For two comparable fanouts of degree two, order them so that $h$ is earlier and $j$ later. If one use of $h$ lies in the formula rooted at $j$, that writer is read-once on this use and its own nonempty set of original variables. The main formula uses the other $h$ position and both $j$ positions. If both uses of $h$ lie in the $j$ writer, the union of the two writers' original inputs enters the exterior only through $j$. This union is proper by the first-exterior-gate argument. The one-bit cut replaces that entire region by a read-once OR, reducing the rank by at least one, so the rank-one template already covers the case.
- With merged outputs, the appended root connects to the common output by two parallel edges and adds one to the ordinary single-output surplus. At augmented rank one the common output is a read-once formula. At augmented rank two the ordinary cone has a single degree-two fanout. Its proper input support is an OR by the one-bit cut, so the common output is a formula on two positions of the OR signal and one position for every other input. Check that the common output rejects both restricted witnesses.

Every template builds a directed acyclic circuit of rank at most its stated budget. Simplifying any equal-argument gate or unused wire only lowers the rank. The list is therefore both necessary and sufficient in the stated *local* model.

## Enumeration

An integer truth vector records the value of a signal on the empty input, all singletons, all unordered pairs, and the two witness rows. For any nonempty multiset of formal leaf positions, enumerate its possible formula vectors by splitting the positions into two nonempty children and combining their vectors by bitwise AND and OR. Induction on the number of positions proves completeness of this recursion. Identical vectors can be merged because all later uses examine only their recorded coordinates. Apply this recursion to every writer and both main children of each template. A candidate passes when its output conjunction gives the specified graph rows and the outputs have the two opposing witness rejections, in either orientation.

The procedure has no global resource bound as a function of input size. The command-line replay is limited to seven vertices. `3` is a truncated answer, meaning rank at least three under only these local constraints.

## An exact local improvement on orbit 0

The pinned orbit has witness IDs `(39,71)`. On the six input vertices $(a,b,c,d,e,f)=(1,14,2,15,3,16)$, the true-pair graph is the path in that order. The witnesses restrict to $\{a,c,f\}$ and $\{a,c\}$. The older game has value two on this state. Its one-fanout graph decomposition is a union of two stars because this graph is C4-free. A star uses at most two edges of a path, so two stars cannot cover this five-edge path. The matching game upper bound follows by deleting $c$ and leaving two stars. Every proper connected free restriction is a path with at most five vertices and also admits a central vertex deletion leaving stars.

The template enumeration reports rank at least three. A separate architecture CNF confirms the result without using the template classification. A normalized local two-output cone with $m=6$ essential variables and $g$ gates has augmented rank $g-6+2$. A rank-two circuit would give a six-gate circuit, padding unused gates if necessary. `surplus_two_cnf.py` chooses one AND/OR kind and two ordered earlier parents for each gate, plus an output wire for each output. Each row enforces the gate truth tables, the required graph test or witness rejection, and the same architecture across all rows. Its 756-variable, 8,119-clause input has a DRAT refutation accepted by `drat-trim`. `lrat-check` independently accepted the converted LRAT. These replays give a computed exact exclusion of six gates in the local model.

Rank three is attained. Use the same output at both ends, computed by
\[
 (b\land(a\lor c))\lor(d\land(c\lor e))\lor(e\land f).
\]
This uses seven binary gates, accepts exactly the five path pairs, and rejects the empty input, all singletons and both independent witnesses. The result supplies a new local state worth. It does not evaluate the full game with these new worths. The first seven-vertex scout did not return a verdict within the bounded multi-state run.

## Replay

Use Python 3.14.4, Kissat 4.0.4 revision `8af8e56f174b778aef3aa45af9f739b2a5f492c2`, and checkers at `marijnheule/drat-trim` revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. Run from this directory with `SCRATCH` set to an existing scratch directory.

```sh
ulimit -v 2500000
timeout 25 nice -n 10 python3 surplus_two.py 0 1 14 2 15 3 16
python3 surplus_two_cnf.py 0 6 "$SCRATCH/path6.cnf" 1 14 2 15 3 16
xz -dc orbit000-path6-g6.drat.xz > "$SCRATCH/path6.drat"
timeout 45 nice -n 10 drat-trim "$SCRATCH/path6.cnf" "$SCRATCH/path6.drat" -L "$SCRATCH/path6.lrat"
timeout 25 nice -n 10 lrat-check "$SCRATCH/path6.cnf" "$SCRATCH/path6.lrat"
```

To regenerate the DRAT, use `timeout 60 nice -n 10 kissat --no-binary "$SCRATCH/path6.cnf" "$SCRATCH/path6-new.drat"`. Kissat returned exit 20. The trace contains RAT steps, so the result is an independent computational check. `surplus-two-replay.log` and `path6-independent.log` record the inputs, hashes, and exact replay results.

## Transfer to the restriction game

`witness_check` can give a six-vertex path state an immediate lower worth of three. The path must contain the two certified witness subsets in path order, allowing a reversal and an exchange of the witness roles. Monotonicity makes rejection pass from each actual witness to its certified subset. This transfer uses the verified six-vertex refutation with the same local assumptions. The five compiled controls check both symmetries, the original ordering, a missing witness vertex, and an extra graph edge.

```sh
g++ -std=c++20 -O0 -Wall -Wextra -Werror path-worth-control.cpp -o "$SCRATCH/path-worth-control"
"$SCRATCH/path-worth-control"
g++ -std=c++20 -O3 -Wall -Wextra -Werror witness_check.cpp -o "$SCRATCH/witness_check"
python3 -c 'from replay import problem; print(*problem(0)[0], sep="\n"); print(0, *problem(0)[2])' > "$SCRATCH/orbit0.txt"
timeout 60 nice -n 10 "$SCRATCH/witness_check" 11 path6 < "$SCRATCH/orbit0.txt"
```

The orbit-zero threshold replay completed. Its augmented game value is still
below 11, so this local improvement alone gives no stronger global bound.
`codex-orbit0-path-threshold.log` pins the input, binary and verdict.
`path-worth-control.log` records the passed local transfer controls.
