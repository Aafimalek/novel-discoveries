# Three structural reductions at the 42-omission budget

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, eight isolates, and \(L\ge4\) leaves. Write
\(P\) for its source-containing isolate traces and \(B\) for the
source-avoiding members. If \((d,a,b,c)\) count missing traces at
ranks 3–6 and \(d+a+b+c\le42\), then

1. At most one six is missing.
2. Every present four has a present five-extension.
3. Some four extending each pair is present.

These are written reductions with an exact finite arithmetic check.
They are the prerequisites for extending the [41-budget projection](forty-one-omissions.md).

Use \(S=\sum_T(b_T-\mathbf 1_{T\notin P})(2|T|-8)\le0\), where
\(b_T\) is the exact avoiding slice size at \(T\).
A present chain of length four, five or six above a trace
gives the respective caps \(L+1,1,0\) on its avoiding slice.
A strict comparable pair in an avoiding slice, joined with
another avoiding member adding a trace point, gives a
three-member avoiding chain. It is forbidden under four
source-containing members. The avoiding full trace supplies
at least \(8(L+1)\).

## Two missing sixes

Each missing six contains at least five missing fives. Those
fives require at least ten missing fours within the six,
since each missing five contains at least four missing fours,
and a four lies in at most two fives of that six. Similarly,
each missing four needs at least three missing triples and
each triple lies in at most three fours of the six. Hence
each missing six has at least as many internal missing triples
as internal missing fours.

Suppose the two sixes share at most four points. They require
ten different missing fives, at least nineteen missing fours,
and ten internal missing triples from the first six. At
least nine of the second six's missing fours lie outside
the first. Each has at most one triple from inside the first
six and needs at least two other missing triples. Those
outside triples have degree at most three into the missing
fours of the second six. There are therefore at least six
additional missing triples, forcing more than 42 holes.

The two sixes instead share a five \(U\). Write them \(U+x,U+y\).
They give \(b\ge9\), \(a\ge15\), and \(d\ge14\).
For the last bound, each six has at least five missing fours
containing its outer point and hence at least four internal
missing triples containing that point. These four from
one six add to the ten internal missing triples of the other.

If either six had at least eleven internal missing fours,
then it would also have at least eleven internal missing
triples, hence \(d\ge15\). If both sixes had at least eleven
missing fours then \(a\ge17\). If the other six instead had
exactly ten, its missing fours are exactly the pairwise
intersections of its five missing fives. Indeed the five
missing fives supply twenty incidences into the ten fours,
and each four supplies at most two. At most four of those
fours lie entirely in \(U\): they are the intersections
using \(U\) if it is missing. This again yields \(a\ge17\),
so \(d+a+b+c\ge15+17+9+2=43\).
Consequently each six contains exactly ten missing fours
and exactly five missing fives.

The common five \(U\) is missing, since otherwise every
internal missing four of either six contains its outer
point, requiring twenty different four holes. The four
missing fours inside \(U\) from either side are the four
fours containing a point \(w\in U\), which can initially
depend on the side. In that six, all ten missing fours are
the fours containing \(w\).

If the two points \(w\) differ, there are only three shared
four holes, giving \(a\ge17\) and therefore \(d=14\). The
outside incidence argument then forces exactly ten internal
missing triples in each six. These triples need degree three
into the ten four holes, as they supply thirty incidences
in total. So they are exactly the ten internal triples
through that side's \(w\). For different \(w\), the
two sets of triples meet in only three triples in \(U\),
giving at least seventeen distinct missing triples.
This is impossible.

Thus the two sides have the same \(w\) and force at least
41 omissions within \(U+x+y\): sixteen fours, nine fives,
two sixes, and at least fourteen triples. Let \(z\) be the
eighth isolate. There is at most one missing trace of rank
at least three containing \(z\).

Every trace of rank at most two has multiple four-extensions
containing \(z\). One is present and extends through present ranks
five to eight, since at most one of the traces containing \(z\)
is a hole and there are multiple choices at each step before
rank seven. This supplies a length-five chain, or length six
if the original trace is present. Consequently all their scores
are nonnegative.

Every triple through \(z\) also has a present four-to-eight chain.
A triple \(T\) avoiding \(z\) has this chain whenever its specific
four-extension \(T\cup\{z\}\) is present. Only when the sole outside
hole is a four can one triple fail this argument. Then that triple
has a present five-to-eight chain through \(z\), so costs at most
\(2L\), and the single extra hole is used, giving \(b=9,c=2\).

Without such a rank-four outside hole,
\(S\ge8(L+1)-2\cdot10-4\cdot3>0\) since all low scores are
nonnegative. With the hole, \(S\ge8(L+1)-26-2L=6L-18>0\).
This eliminates two missing sixes.

## A present four with no present five-extension

Let \(A\) be such a four. Its four extending fives and the
sixteen single-replacement fours are missing as in the
[41-budget proof](forty-one-structure.md#a-present-four-with-no-present-five-extension).
The forced 48 triple incidences give \(d\ge20\), as only
the four triples inside \(A\) have degree four and all
other triples have degree at most two. Only two extra holes
are available above \((d,a,b,c)\ge(20,16,4,0)\).

If a six were missing, it would require five missing fives
and ten missing fours within it. Thus the whole budget
would be \((20,16,5,1)\), with the sixteen missing fours
exactly the replacement fours. A six meeting \(A\) in \(k\)
points contains only \(\binom{k}{3}(6-k)\) replacement fours,
at most eight. Hence all sixes are present.

Every other present four has at most one five-extension in
common with \(A\), and at most two further missing five
extensions. So it extends to a present five. Every triple
not inside \(A\) has at most two of its four-extensions in
the replacement pattern and at most two further missing
extensions, so it has a present four distinct from \(A\).
A trace of size at most two extends to such a noninternal
triple. All their score contributions are nonnegative by the
chain caps.

An internal triple has the present four-member chain
\(A\to 6\to7\to8\). At most one absent internal slice
can repeat by the join obstruction under this chain. Its
cost is at most \(2L\). If \(r\) internal triples are missing,
\(48\le4r+2(22-r)\) gives \(r\ge2\); each of at most two
present internal triples costs at most two. There are at
most six missing fives. Hence \(S\ge8(L+1)-2L-4-12>0\).

## A full missing four-star over a pair

The proof at budget 41 supplies at least 36 mandatory holes,
15 fours over the star pair \(U\) and at least 21 triples.
The pair itself is absent, since otherwise union closure
would force all thirty noncore triples from the star fours
to be missing. Let \(g\) count missing fours outside the
star. Here \(g+b+c\le6\). If \(b\ge4\) then \(g\le2\),
so every missing five must contain \(U\) and needs an
outside-star hole underneath it. An outside-star four can
lie in at most one five containing \(U\), namely its union
with \(U\) if that has rank five. Thus \(b\le g\le2\), a
contradiction. So \(b\le3\) and \(c=0\).

Outside the six core triples \(U+i\), an exceptional triple
needs at least four extra four holes. Two such triples share
at most one, so at most one exists with \(g\le6\). Every
small trace other than \(U\) can extend to a nonexceptional
triple, giving a nonnegative score, as in the 41-budget
proof. The nonexceptional triples also have nonnegative scores.
Every four extends to a present five because \(b\le3\).

Two absent core slices with negative scores would both repeat,
and would join to a trace of rank at most four, below a
four-member chain starting at a present five. Thus at most
one has negative score, with cost at most \(4L\). The one
possible present core triple costs at most two. The one
exceptional triple off the star costs at most \(2L\). This
gives \(S\ge8(L+1)-4L-2-2L-6=2L>0\).

## Consequence for regenerating the projection

Let a triple be exceptional when all five of its four-extensions
are missing. Even at budget 42 such a triple has a present
five-extension: if all ten of its five-extensions were missing,
each would require at least two missing fours besides the two
containing the triple. Those twenty holes are distinct and
disjoint from its five four-extensions. This already forces
\(b\ge10,a\ge25,d\ge15\) by the triple/four incidence bound.

The three reductions and the exceptional-triple observation
recover the same chain caps and score assumptions as at 41:
\(c\le1\), nonnegative score below rank three and on all
nonexceptional triples, and the same repeat graph rule.
A projection with budget 42 is therefore a valid next
computation. The old residual counts and exclusion do not
carry over. The completed group ledger is below.

## Checked focus at three exceptional triples and sixteen fours

For the group \((t,a)=(3,16)\), the 42-budget projection yields 150
score residuals. Enumerating the exact five- and six-hole choices
retains 66 choices to test and leaves 18 after the exact repeat
graph. These are six masks with \(d=16,17,18\), \(b=7,c=1\), and all
three exceptional triples missing. The [earlier capacity proof](forty-one-omissions.md#six-masks-with-three-repeated-triples)
uses present ranks four and above only, so it applies to \(d=18\)
as well. It bounds \(|B|\) by 53 for \(L=4\) and 68 for \(L=5\).
Both contradict \(|B|\ge|P|\ge219-42=177\). Thus the full focus
group is excluded. The remaining groups are addressed below.

From this directory, using Node.js and CPython:

```sh
python3 -B replay-forty-two-structure.py
node --max-old-space-size=256 enumerate-forty.cjs 42 3,16 > projected-focus42.json
python3 -B refine-forty-one.py projected-focus42.json refined-focus42.json --budget 42
python3 -B exclude-forty-one.py refined-focus42.json --budget-42-focus
```

Omitting `3,16` stages the full budget-42 enumeration. The
focus-specific exclusion command applies only to the checked group.
The [receipt](forty-two-structure-replay.txt) pins the scripts,
focused inputs, and exact output.

## Bounded continuation of the projection

The Linux group runner finished 24 additional groups under a 90-second
overall cap and a 14-second per-group cap. The finite projection and
exact refinement produced an empty residual list in 22 of the completed
groups. In `(3,17)` the counts were 1,800 projected cases, 810 exact
choices, and 90 residuals. In `(4,17)` they were 146, 2, and 2.
The two nonempty outputs are retained as `refined-42-3-17.json` and
`refined-42-4-17.json`. Groups `(1,14)`, `(1,15)`, and `(4,18)`
timed out. Later groups were outside the wall-clock cap.

These are exact enumerator and refinement results under the structural
reductions above. The next section checks and excludes the 92 residuals. The receipts are
`budget42-batch-summary.jsonl` and `budget42-batch-replay.log`.

```sh
node enumerate-forty.cjs 42 --list-groups
python3 -B run-forty-two-groups.py WORK --node NODE --seconds 90 --group-seconds 14 --skip 3,16
```

## Excluding the two nonempty batch groups

For every row of `(3,17)`, the three exceptional triples are missing,
with seven missing fives and one missing six. The score calculation
from the three-triple case at budget 41 depends on these numbers and
the nonnegativity of the other low-rank contributions. In particular,
with total exceptional-slice mass \(M\), it still gives
\(S\ge8L-4-2M\). The 17 missing fours determine which upper chains are
available but do not change this score inequality.

If \(S\le0\), then \(M\ge4L-2\). Each slice has size at most \(L+1\),
so \(L\le5\) and all three slices repeat. The remaining positive charge
from ranks five and higher is at most \(10-2L\). As in the
[three-triple argument](forty-one-omissions.md#six-masks-with-three-repeated-triples),
the full slice has \(L+1\) members, ranks six and seven are empty, and
at most \(\lfloor(10-2L)/2\rfloor\) members have rank five. For each
four-hole mask the replay checks all the required joins and bounds
the remaining rank-at-most-four slices. All 90 masks give
\(|B|\le53\) at \(L=4\) and \(|B|\le68\) at \(L=5\).

The two rows of `(4,17)` have the exact four-hole mask, exceptional
triples, missing fives and present sixes of the
[co-leaf core at budget 41](forty-one-omissions.md#the-remaining-four-triple-core).
The equality argument therefore gives the same leaf-frequency bound.
Only the total source count changes, to \(|\mathcal P|\ge177\). Its
score for the selected leaf is at least \(177-11=166>0\).

This excludes both groups under the same weak ground-minimal,
one-source, eight-isolate and height-at-most-six assumptions. The
written deductions use the independently replayed longest upper
chains and rank capacities in `budget42-batch-exclusions.log`.
At this checkpoint the exclusion still required the unfinished
groups.

```sh
python3 -B exclude-batch-forty-two.py
```

## Additional projection groups and the larger co-leaf class

A second bounded batch finished 16 new groups, with empty refined lists
in 15. Group `(4,18)` had 131 projected cases, 169 refined choices,
and 36 residuals. Tests in `(5,21)` and `(5,22)` hit their individual
wall limits. Alongside the focused `(3,16)` run and the first batch, the
combined projection covered **41 of the 45** listed groups. The four
remaining by enumeration were `(1,14)`, `(1,15)`, `(5,21)`, and `(5,22)`.

All 36 residuals in `(4,18)` have four missing exceptional triples,
four missing fives, and no missing six. The same score calculation
forces equality and fills the four exceptional slices. The replay
checks that all triple-pair unions equal a single four-set \(U\), that
the four missing fives are its five-extensions, and that the same
outside join obstruction holds for every rank-at-most-four trace.
The co-leaf argument therefore applies even with an extra missing
four. In every row it forces a leaf-frequency score of at least
\(177-11=166>0\).

The exact data and checks are in `budget42-projection-groups.json`,
`budget42-tail-summary.jsonl`, `refined-42-4-18.json`, and the two
tail logs. Run `python3 -B exclude-batch-forty-two.py` to replay all
128 closed residuals from the two batches.

## One exceptional triple and fourteen or fifteen four-holes

The two groups `(1,14)` and `(1,15)` are excluded by a written
Kruskal–Katona argument under the same budget-42 assumptions. Let
\(t=1\) and let \(a\) be 14 or 15. Write \(b,c\) for the counts
of missing fives and sixes. The prior score bound, \(b\le a\),
\(c\le1\), and \(\alpha\le1\) imply \(c=1\) and \(b\ge14\).
Indeed a nonpositive score requires
\(40-6\alpha-2-2b-4c\le0\).

Let \(A\) consist of the complements of the missing fours in the
eight-isolate set. Its lower shadow contains at least 20 triples by
Kruskal–Katona. The first 15 fours in colex are all fours on the
first six labels. Removing the last four leaves the same 20 triples
in the shadow, since every triple on those six has three extensions.
Each of the \(b\) missing fives has at least four missing immediate
subtraces by union closure. Its complement is therefore a distinct
triple of degree at least four in the shadow of \(A\). Counting
incidences of a four in \(A\) with its triples gives
\[
  4a \ge |\partial A| + 3b \ge 20+3\cdot14=62,
\]
contradicting \(a\le15\).

The standard shadow minimization theorem is `Finset.kruskal_katona`
in `Mathlib/Combinatorics/SetFamily/KruskalKatona.lean` at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The deductions above
are a written proof. The finite colex and incidence arithmetic audit
is in `budget42-one-exceptional.log` and can be replayed with
`python3 -B check-budget42-one-exceptional.py`. This leaves
`(5,21)` and `(5,22)` as the unfinished budget-42 groups.

## Bounded retry of the last two groups

The 30-second retry closed group `(5,22)`, which represents 22
missing fours and at least five exceptional triples. Its 60,292
distinct incidence masks left 9,130 after the earlier reductions.
The score projection checked 9,336 scenarios and produced an empty
list. Exact refinement accepted that empty projection. Group
`(5,21)` exhausted the 256 MB Node heap after a previous wall timeout,
so this group remains open pending a different enumeration method.

Replay with pinned Node.js 26.13.1 and CPython on Linux.

```sh
skip=$(python3 -c 'import json; print(*[f"{t},{a}" for t,a,_ in json.load(open("budget42-projection-groups.json")) if (t,a) not in {(5,21),(5,22)}])')
python3 -B run-forty-two-groups.py WORK --node NODE --seconds 90 --group-seconds 30 \
  --first 5,21 5,22 --skip $skip
```

The method, exact input and executable hashes are in the earlier
batch receipts. The retry group receipts are
`budget42-retry-summary.jsonl`, `budget42-retry-5-22.log`, and
`budget42-retry-5-21.log`.

## Budget 42 closed

In a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source and exactly eight isolates, at least **43**
source-containing isolate traces of size at least three are absent.
This is a written proof with exact finite replays. The argument uses
the prior one-source reduction to at least four leaves and to the
presence of every trace of ranks seven and eight.

The final group `(5,21)` covers at least five exceptional triples
and exactly 21 missing fours. The C++ replay designates five such
triples and brings one to the labels {0,1,2}. It reduces the union of
their shadows under permutations stabilizing those three labels,
then adds every completion of the four-hole mask. At a partial mask,
adding each further four raises the sum of the largest allowed
triple degrees by at most four. If the resulting bound is below the
required three incidences per missing four, the entire completion
branch is impossible. The remaining masks are streamed directly
through the pair-star and score checks.

For each mask the least feasible triple count follows by greedily
summing degrees in decreasing order. Using that count can only
relax the remaining budget. The repeat upper bound is the maximum
clique in the graph of pairs that could repeat together. A pair whose
union is a four is disallowed when some present five must extend the
union. This is guaranteed if there are fewer than four five holes or
fewer than four eligible five holes over the union. All scenarios
with a nonpositive lower bound or a repeat upper bound above four
would be emitted. The C++ program emitted zero. The original Node
enumerator independently emitted the same empty projection, after
moving its existing pair-star filter before allocation so the
discarded masks no longer fill the heap. The control group `(5,22)`
also matched the original output exactly.

The group ledger independently regenerates all 45 necessary
`(t,a)` groups, checks input hashes, and replays the 146 retained
cases through their written deductions. It also checks the two
one-exceptional-triple exclusions above. Every group is excluded,
contradicting the assumption of at most 42 omissions.

From this directory on Linux, with the pinned Node.js and a fresh
scratch directory `WORK`:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror project-five-exceptional.cpp -o "$WORK/project-five-exceptional"
(ulimit -v 2500000; timeout 55 nice -n 10 "$WORK/project-five-exceptional" 42 21) > "$WORK/final-cpp.json"
python3 -B replay-budget42-star-filter.py "$WORK/early-star.cjs"
(ulimit -v 2500000; timeout 55 nice -n 10 "$NODE" --max-old-space-size=256 "$WORK/early-star.cjs" 42 5,21) > "$WORK/final-node.json"
cmp "$WORK/final-cpp.json" "$WORK/final-node.json"
python3 -B refine-forty-one.py "$WORK/final-cpp.json" "$WORK/final-refined.json" --budget 42
python3 -B check-budget42-coverage.py
```

The command and hash receipts are `budget42-final-stream.log`,
`budget42-final-independent.log`, and `budget42-coverage.log`.
The first unresolved eight-isolate omission count is 43.
