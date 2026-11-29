# The Singer shared list needs at least 24 gates

Use the normalized Singer circuit instance and gate semantics specified in
the replay README. This argument applies to every witness pair because both
outputs accept each retained incidence and their hit families on the
reduced quadrangles are disjoint.

Let F be the conjunction of the two outputs, computed using one extra gate.
On setting the two erased coordinates to zero, F accepts each retained
incidence and rejects each reduced quadrangle. Monotonicity then determines
F on all inputs of size at most two. It is false on zero and every
singleton. Its graph of true pairs is exactly the retained incidence graph
G on the 24 active variables. The checker verifies that every nonedge is
contained in a rejected quadrangle, and that each active vertex has an edge.
In particular all 24 variables are essential.

We use three finite properties verified by the checker. G is bipartite
and has no 4-cycle. It is connected and remains connected after every
single-vertex deletion. The full graph and every such deletion are
incomplete as bipartite graphs with their displayed point and line sides.

## Read-once formulas

Consider any Boolean function with all singleton inputs false whose
true-pair graph is connected, bipartite, and incomplete bipartite. A
monotone read-once formula cannot compute it. Simplify constants and
unary gates first. If the root is OR, each child already rejects zero
and all singletons. A pair that straddles the split of the root's two
children is therefore rejected. Connectivity rules this out. If the
root is AND, no true pair can have both variables in the same child,
since each child rejects its zero input. In fact each child is
nonconstant and has only positive, distinct input occurrences, so it
rejects zero. The child split therefore gives a bipartition of the
connected graph, which agrees with the displayed bipartition up to
swapping. Every vertex lies on a true pair. Hence each child accepts
every singleton on its side, making the pair graph complete bipartite.
These arguments also apply to every restriction of F obtained by
setting one active variable to zero.

## The circuit with one extra edge

Suppose F has an implementation using at most 24 monotone fan-in-two
gates. Normalize by replacing unavailable wires and erased variables with
false, propagating constants, eliminating unary gates and repeated
arguments, and retaining only the output cone. These operations never
increase the gate count. All 24 active inputs remain, and each surviving
gate has exactly two distinct parents. The cone is a directed acyclic
graph with every node other than its root feeding at least one other node.
If it has g gates, it has 2g edges and g+24 nodes. Therefore g is 23 or
24. At g=23, every nonroot node has one outgoing edge, giving a read-once
formula. At g=24 exactly one node H has two outgoing edges, with one
outgoing edge at every other nonroot node.

Let S be the input variables feeding H, including H itself if it is an
input, and let T be the other variables. The cone of H is a read-once
formula: H itself cannot feed back into that cone, so each other node
in it has one outgoing edge. An edge from any node in that cone other
than H to the exterior would give a second fanout node. Consequently all
information from S reaches the exterior through the single Boolean
value at H. The set S is nonempty, since constants have been eliminated.
The set T is also nonempty. Otherwise the first exterior gate in a
topological ordering could read only H, contradicting distinct parents.

If S is a singleton, set its variable to zero. Propagation removes H
and leaves a read-once formula on T. If T is a singleton, set its
variable to zero. The output is then a monotone Boolean function of
the value at H alone. The restriction of F is nonconstant because its
pair graph is connected on 23 vertices and zero is rejected. A
nonconstant monotone Boolean function on one bit is the identity, giving
the read-once cone of H as a formula for the restriction. Both cases
contradict the read-once obstruction.

Finally suppose both S and T have at least two vertices. Evaluating H
on the zero assignment gives false. Define A to be the vertices of S
whose singleton makes H true. For x in S outside A and y in T, the output
on the pair {x,y} is the output on the singleton {y}, hence false. For
x in A, the output on {x,y} depends only on y, since H receives the same
value for every such x. Thus the cross edges must have the form A × B
for some B contained in T. Connectivity makes A and B nonempty. If
each has at least two vertices this rectangle gives a 4-cycle. If A
has one vertex, deleting it disconnects S's remaining vertices from T.
The case of a singleton B is symmetric. Each possibility contradicts
a checked graph property.

The conjunction therefore takes at least 25 gates, and the shared list
takes at least 24. This is a written circuit argument with an exact
finite replay for its graph premises. The assigned 56-gate bound remains
open.
