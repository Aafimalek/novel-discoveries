# Signed route surplus and bounded follow-up search

This is a necessary condition for a 17-vertex example, not an exclusion
of order 17. It is not yet formalized in Lean.

Let δ(x)=out(x)−in(x), let S be the skew adjacency matrix, let d be the
total-degree function, and set I(x)=1 when x is adjacent to the anchor
and zero otherwise. For x≠y let e(x,y) be the number of routes joining
the pair minus one. This is a nonnegative integer in an oriented clique.
Set e(x)=∑_{y≠x} e(x,y). Summing the route contributions of all
neighbors of x gives

    2(e(x)+16) = 7d(x) − I(x) + (Sδ)(x).

Indeed an outgoing arc to y contributes one direct route and out(y)
continuations; an incoming arc from y contributes one direct route
and in(y) continuations. The neighboring degree sum is 5d(x)−I(x).
Multiplying by δ(x) and summing cancels the skew term, since
δᵀSδ=0. Also ∑δ(x)=0 and ∑d(x)δ(x)=−δ(0). It follows that

    2 ∑_{x<y} e(x,y)(δ(x)+δ(y)) = −7δ(0) − ∑_{x adjacent to 0} δ(x).

In a pinned anchor case, all multiplicities e(0,x) are fixed. The
nonanchor imbalance counts must sum to −δ(0), and there are
6−(a−2)²−2b total excess routes. The script enumerates the remaining
imbalance histograms and possible imbalances at repeated exterior
endpoints. For excess routes not involving the anchor, it permits
arbitrary reuse of a sum of two distinct nonanchor vertex imbalances.
This is a relaxation: failure is an exclusion, success is only
permission to continue searching. Run from this directory:

    PYTHONPATH=.. python weighted.py

Expected: the weighted test removes 53 of 58 one-out and 22 of 195
two-out patterns. These overlap the earlier certificate list and must
not be added to it.

## Bounded certificate generation

The hosted pilot covers a selected subset of still-difficult
(anchor pattern, total unbalanced count) pairs. It is not a complete
coverage manifest. The constraints include total and local excess-route
counts and only the imbalance histograms passing the relaxation.
The generator checks the unit-propagation trace before removing
fixed literals. The run saves DIMACS and independently checked LRAT
for any successfully certified exclusion, with the input hashes and
the unit trace; outside time or proof-size limits are reported as such.
A SAT witness is checked against every clause and all 136 graph pairs.
No result in this workflow is, by itself, a Lean proof.

For a local Linux run with CaDiCaL (LRAT output support):

    cc -O2 lrat-check.c -o lrat-check
    PYTHONPATH=.. python hosted.py 0 8 --seconds 180

Other shards are 1 through 7. The LRAT checker carries its upstream
copyright and license in the source.
