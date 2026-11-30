# One-source Frankl counterexamples with at least seven isolates

**Written restrictions, not yet checked by Lean.** In a weak
ground-minimal counterexample of height at most six, with one forcing
source and $q$ isolated points, let $m$ count the missing
source-containing isolate traces of cardinality at least three. Then:

- If $q=7$, then $m\ge17$ by the leaf-weighted [twelve-](seven-isolates-omissions/twelve-omissions.md), [fourteen-](seven-isolates-omissions/fourteen-omissions.md) and [sixteen-omission](seven-isolates-omissions/sixteen-omissions.md) exclusions (earlier: $m\ge8$, then $m\ge9$).
- If $q=8$, then $m\ge5$.
- If $q\ge9$, then $m\ge(q-8)\binom q2$.

These are new necessary conditions, not exhaustive case exclusions or a
proof of the height-six conjecture.

## Setup

Use the [one-source setup](../one-source-five-isolates/README.md).
Write $I$ for the isolates, $L$ for the number of leaves, $P$ for
the isolate traces of the source-containing members, and $B$ for the
source-avoiding subfamily. The source forces all leaves, so every trace
of $P$ determines one member. The co-isolate maxima give all
$(q-1)$-traces and the full trace $I$ in $P$. The avoiding top and
the $L$ co-leaf maxima give at least $L+1$ distinct members with full
trace in $B$. In the $q=7,8$ cases, the 12-element theorem cited in
the setup gives $L\ge12-q$, i.e., $L\ge5,4$, respectively:
the ground has $q+L+1$ points and a weak counterexample on at most 12
points becomes a counterexample to the customary version after adding
the empty set.

For a trace $T\subseteq I$, let $b_T$ count its members in $B$
and let $h(T)$ be the largest length of a chain of $P$ traces
all containing $T$. Such a chain extends any chain in the exact
$T$-slice of $B$, since every source-containing member also
contains all leaves. Thus $b_T=0$ if $h(T)\ge6$,
$b_T\le1$ if $h(T)\ge5$, and $b_T\le L+1$ if $h(T)\ge4$.
For the last assertion the slice is union-closed; after erasing $T$
it has height at most two on the leaves. Distinct proper members omit
disjoint nonempty parts of its maximum.

The score of a trace is $w(T)=2|T|-q$. Summing the weak
frequency inequalities over the isolates shows that the total score
`S` of all members is nonpositive. Since the sum of the scores in
the entire Boolean cube is zero, equivalently
$$
 S=\sum_{T\subseteq I}\bigl(b_T-\mathbf1_{T\notin P}\bigr)w(T)\le0.
$$

## Chains avoiding omitted traces

If a trace has $d$ points outside it, cyclically order those $d$
points and add them one at a time from each of the $d$ possible
starting positions. At each interior rank the $d$ different cyclic
intervals are distinct. The resulting saturated chains share no
interior trace. Therefore fewer than $d$ interior holes cannot
block every chain. Its endpoints need not both be in $P$ when the
argument uses just the interior points and the full trace.

## Seven isolates

Suppose $m\le4$. A three-trace $T$ has four extensions of rank
four. If $p>0$ of the four rank-four extensions are
present and no four-member chain lies strictly above $T$, every
rank-five extension of those $p$ traces is omitted, since the
forced ranks six and seven would complete a chain. Such rank-five
traces correspond to pairs of the four points outside $T$ with
at least one endpoint among the $p$ points indexing the present
four-traces. This would require at least
`(4-p) + 6 - choose(4-p, 2)` rank-four and rank-five holes,
which is at least six for $1\le p\le4$.

The only possible exception is therefore a three-trace $T_*$ all
four of whose four-trace extensions are holes. This uses the entire
budget, so every three-trace then belongs to $P$; there is no second
exception because two different three-traces have at most one common
four-trace extension. A missing three-trace is never the exception.
If there is no exception, $h(T)\ge4$ for every three-trace,
and $h(T)\ge5$ if it is in $P$. An exceptional three-trace has
$h(T_*)\ge4$ by starting with $T_*$ and then taking ranks five,
six, seven. Each trace of size at most two has at least five
three-trace supersets. At least one is present and not exceptional:
without the exception there are at most four triple holes, and with
the exception there are none.
Consequently $h(T)\ge5$ for these smaller traces and $h(T)\ge6$
if $T\in P$. The terms of the score identity for $|T|\le2$ are
therefore nonnegative: if $T\in P$ then $b_T=0$; otherwise
$b_T\le1$ and the omitted trace cancels any negative contribution.

Let $t$ be the number of missing three-traces. Each has score
$-1$ and its net contribution is at least $-L$, since
$b_T\le L+1$ and it is absent from $P$. Let $A$ be the
family of nonexceptional present three-traces that occur in $B$, with $s=|A|$.
Their net score is $-s$, since each occurs exactly once in $B$.
The other $m-t$ high holes are of rank four or five, and each can
cost at most three. All rank-six traces belong to $P$. If $r$ is
the number of distinct rank-six unions of disjoint pairs from $A$,
these $r$ traces also occur in $B$ by union closure and contribute
at least $5r$. The full trace contributes at least $7(L+1)$.

The graph of disjoint triples on seven points is 4-regular on 35
vertices. If $e$ is the number of edges induced by $A$, counting
degrees from $A$ and bounding the cut by the degrees from its
complement gives $2e\ge4s-4(35-s)$, hence $e\ge4s-70$.
A six-set supports at most ten unordered pairs of complementary triples,
so $10r\ge e$. If $s\le17$, then $s-5r\le17$ directly;
otherwise $5r\ge(4s-70)/2$, so $s-5r\le35-s\le17$.
If there is no exception, combining the score bounds gives
$$
 S\ge7(L+1)-3(m-t)-Lt-s+5r
   \ge(7-t)L-10-3(m-t)
   \ge25-3m-2t\ge5.
$$
This contradicts $S\le0$. In the exceptional case the four holes
each have rank four and score one. The exceptional three-trace can
cost at most $L+1$ in $B$. Thus
$$
S\ge7(L+1)-4-(L+1)-s+5r\ge6(L+1)-21\ge15
$$
again contradicting $S\le0$.

## Eight isolates

Suppose $m\le4$. Any three-trace has five cyclic extensions, so
there is a five-member $P$-chain strictly above it. If the trace is
in $P$, the chain has at least six including that trace. Each
trace of size at most two has at least six three-trace supersets,
one in $P$, so $h(T)\ge6$ for these smaller traces. The same
per-trace cancellation now makes every term of negative score
($|T|\le3$) nonnegative: every negative-score
trace in $B$ is an omitted three-trace, with $b_T\le1$.
Each positive-score hole costs at most four (rank seven and eight
are forced). The full trace contributes at least $8(L+1)$.
Thus $S\ge8(L+1)-4m\ge24>0$.

## Nine or more isolates

For a uniformly random permutation of $I$, its prefix traces at
ranks three through $q$ form a saturated chain of $q-2$ traces.
At most six belong to $P$. Thus at least $q-8$ of those traces
are omitted on every such chain. The rank-$k$ prefix is uniform
among the $\binom qk$ traces, and ranks $q-1,q$ cannot be
omitted. Taking expectations gives the stronger normalized estimate
$$
 \sum_{T\notin P,\ 3\le|T|\le q-2}\frac1{\binom q{|T|}}\ge q-8.
$$
For $q\ge9$ each included binomial coefficient is at least
$\binom q2$, giving the stated numerical lower bound.

## Replay and scope

Run `python3 replay.py` for the original small chain, graph and arithmetic
checks. The [seven-omission exclusion](seven-isolates-omissions/seven-omissions.md)
has its own exact replay and supporting Lean lemmas on comparable
avoiding slices. Budget eight is excluded in [eight-omissions.md](seven-isolates-omissions/eight-omissions.md) (written + exhaustive finite check).
Budgets nine through twelve are excluded in [twelve-omissions.md](seven-isolates-omissions/twelve-omissions.md)
(written proof + two independent exact replays, log `twelve-budget.log`) by
adding the leaf frequency inequalities with weight $1/L$:
$\sum_X(|X\cap I|-3-\mu(X)/L)\le0$, where $\mu(X)$ counts the leaves
missing from $X$. Budgets thirteen and fourteen are excluded in
[fourteen-omissions.md](seven-isolates-omissions/fourteen-omissions.md) (written + two exact
replays, log `fourteen-budget.log`), using the exact maximum number of
exceptional pairs and, for a triple all of whose four-extensions are missing,
a reweighted isolate inequality. Budgets fifteen and sixteen are excluded in
[sixteen-omissions.md](seven-isolates-omissions/sixteen-omissions.md) (written + two exact replays,
log `sixteen-budget.log`) via an LYM antichain bound on the low avoiding
traces. Seventeen omissions is the first unexcluded seven-isolate budget;
[seventeen-obstruction.md](seven-isolates-omissions/seventeen-obstruction.md) records a
computed 17-omission configuration (a deep triple beside a missing complementary
four) for which no fixed weighted sum of the frequency inequalities suffices (written analysis).
With weights depending on the counterexample, a coupling lemma and a bound for rank-three
slices, [seventeen-c1.md](seven-isolates-omissions/seventeen-c1.md) excludes that configuration
when both slices are tall (written + two exact replays, log `seventeen-c1.log`);
[seventeen-c2.md](seven-isolates-omissions/seventeen-c2.md) does the same for C2 with one fixed
weighting (log `seventeen-c2.log`). The other numbers of forcing sources are not covered here.
