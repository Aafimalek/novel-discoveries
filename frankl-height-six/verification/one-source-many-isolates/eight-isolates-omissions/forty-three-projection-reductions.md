# Four-extension reductions at the 43-omission budget

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 43
missing source-containing isolate traces of rank at least three.
Every present four has a present five-extension, and every pair
has a present four-extension. These are written reductions with
an exact replay of the finite counts.

Use the notation and the height and score deductions at
[budget 42](forty-two-structure.md). The separate
[two-six argument](forty-three-two-sixes.md) gives (cle1).

## A present four with no present five-extension

If a present four (A) had no present five-extension, every
single-replacement four and every five containing (A) would
be missing. There are sixteen such fours and four such fives.
The fours provide 48 required incidences into missing triples.
The four internal triples have degree four, and the rest have
degree at most two, so (dge20). Only three holes are available
beyond these mandatory counts.

If a six were missing, it would require at least five missing
fives and ten missing fours inside it. There are at most eight
replacement fours in any six. Besides the mandatory counts,
this would require another five, two more fours and the six
itself. Thus (c=0) in this case.

Any other four has at most one five-extension in common with (A).
If at most two more fives are missing, every other present
four extends to a present five. If three more fives are missing,
all four holes are precisely the sixteen replacements of (A).
A second present four without a present five-extension would
force its own sixteen replacements, and that replacement
family differs from (A)'s. The replay checks this distinctness
for all four-sets up to relabeling.

An outside triple has at most two replacement fours above it.
If at most two more fours are missing, it has a present
four-extension distinct from (A). If three more fours are
missing, at most one outside triple can lack a present
four-extension. Two such triples would each need all three
additional four holes, whereas two distinct triples share at
most one four. There are only the four mandatory missing fives
in this case, at most one containing that outside triple. It
therefore has a present five-to-eight chain. Every trace of rank
at most two can extend to a noninternal triple other than this
possible exception, so its score is nonnegative.

The four internal triples have a present four-member chain
starting from (A), using ranks six, seven and eight. By the
same three-member avoiding chain obstruction as at budget 42,
at most one missing internal slice has a negative score, at
cost at most (2L). At least one internal triple is missing
because otherwise (dle23) and total incidence is at most 46.
The at most three present internal triples each cost at most
two. The possible outside exceptional triple costs at most
(2L). Using (ble7) and (c=0) gives
(Sge8(L+1)-4L-6-14=4L-12>0).

## A full missing four-star over a pair

Suppose every four over a pair (U) is missing. As at budget 42,
there are at least 36 mandatory holes, and (U) is missing.
Writing (g) for the number of outside-star four holes, we
have (g+b+cle7). If (bge4), then (gle3). Every missing
five would have to contain (U) to have four missing immediate
subtraces. Each also needs an outside-star four, and each such
four can support at most one five containing (U). This would
give (ble gle3), so (ble3) and (c=0).

Every noncore exceptional triple needs at least four
outside-star holes. Two of those triples need at least seven,
and three need at least nine since their pairwise shadows
overlap in at most one. There are therefore at most two
noncore exceptions. The old score deductions below rank three
apply since each smaller trace other than (U) extends to at
least five off-star triples. Every four has a present
five-extension because (ble3). As at budget 42, at most one
missing core slice contributes negatively at cost at most
(4L), and the one possible present core triple costs at most
two.

If zero or one noncore exceptional triple exists then
(Sge8(L+1)-4L-2-2L-6=2L>0).
If two exist, (g=7) and (b=c=0). Their total cost is at most
(4L), giving (Sge8(L+1)-4L-2-4L=6>0).

Finally any exceptional triple has a present five-extension
at budget 43. The earlier incidence argument for an exceptional
triple all of whose five-extensions are absent forces at
least (10+25+15=50) holes. The starting chain caps for the
budget-42 projection therefore carry over to budget 43.
The budget-43 projection still needs to be run.

Run `python3 -B check-budget43-projection-reductions.py` for the
finite replacement, shadow, and score counts. The
[receipt](budget43-projection-reductions.log) pins the replay.

## Projection groups and the one-exceptional-triple case

The pinned 43-budget enumerator and an independent finite arithmetic
enumeration agree on 49 coarse groups. For an exact exceptional
count (t<5), at most (min(t,d)) of the (d) missing triples
have degree five into the missing fours. The others have degree at
most four. The necessary incidence bound therefore strengthens to
(3ale4d+min(t,d)). This excludes six groups outright and
leaves their complements in the staged list.

For (t=1), nonpositivity requires (bge14) by the score bound
with (cle1) and at most one repeated missing slice. The groups
with (a=14,15,16) have colex shadow sizes (20,20,23), respectively.
In each case (4a<|partial A|+3b) using the shadow argument at
[budget 42](forty-two-structure.md#one-exceptional-triple-and-fourteen-or-fifteen-four-holes).
The fourth group, ((t,a)=(1,17)), falls under the stronger incidence
bound: it needs (dge13), so (a+b+dge44).
This closes all one-exceptional-triple cases at budget 43 under
the stated assumptions.

```sh
python3 -B stage-budget43-projection.py "$WORK" --node "$NODE"
```

Use pinned Node.js 26.13.1 and a fresh `WORK` directory. The
[receipt](budget43-stage.log) gives the exact source and group-list
hashes. The smaller list is `budget43-remaining-groups.json`.
From the same staging run, use the pinned scripts with the budget-43
CLI enabled. The [refiner stage receipt](budget43-refiner.log) verifies
the generated refiner against the empty control.

```sh
(ulimit -v 2500000; timeout 30 nice -n 10 "$NODE" --max-old-space-size=256 \
   "$WORK/enumerate-budget43.cjs" 43 2,14) > "$WORK/projected-2-14.json"
python3 -B "$WORK/refine-budget43.py" "$WORK/projected-2-14.json" \
  "$WORK/refined-2-14.json" --budget 43
```

The shadow argument also gives a uniform upper bound on (b).
If (sigma(a)) is the lower-shadow size of the first (a)
fours in colex, then (3b+sigma(a)le4a). This follows because
the complements of the missing fives each have degree at least
four, and every other shadow triple has degree at least one.

If (c=1), let (fge5) be the number of missing fives
contained in the missing six. Their incidences require at
least (2f) internal missing fours, since each internal four
has at most two extensions in that six. Each of the (b-f)
external missing fives contains at most one internal four
and therefore needs at least three external missing fours.
Each external four has at most four five-extensions, so
[
  3(b-f) le 4(a-2f), qquad 3b+25le 4a .
]
Applying both bounds to the necessary group list excludes
((2,10),(2,11),(2,12),(2,13)) in addition to the one-exceptional
groups. Exactly 36 coarse groups remain. The updated
[receipt](budget43-extra-incidence.log) records both derivations'
group checks and the reduced list hash.

## First bounded replay and the two-exception, fourteen-four group

The bounded replay produced empty exact refinements in ((3,12)),
((3,13)), ((5,15)), and ((5,16)). The ((2,14)) and
((2,15)) enumeration attempts reached the wall limit. The
former is excluded below by a written argument with an
independent finite arithmetic check.

Take (t=2) and (a=14). A nonpositive score requires
(b+2cge12). With (c=0), (bge12), and the colex
bound (3b+sigma(14)le56) gives (b=12). Write (A)
for the complements of the fourteen missing fours.
Equality forces (|partial A|=20). Suppose (A) uses
at least seven labels. Some used label lies in (r)
members with (1le rle8) by the degree sum 56.
The shadow has two disjoint parts. Its part avoiding that
label includes the lower shadow of the (14-r) other fours.
Its part containing the label has the size of the lower
shadow of the (r) underlying triples. The two colex bounds
sum to at least 23 for every such (r). So (A) uses at
most six labels. Each shadow triple can then have degree
at most three, contradicting a missing five.

With (c=1), the earlier bound (3b+25le56) gives
(b=10). Fix the missing six and call fours and fives
external if they contain at least one of the two points
outside it. There are five or six internal missing fives,
each requiring four internal four incidences. If there
are six, at most two external fours remain, which cannot
supply the twelve required external incidences from four
external fives. If there are five, at most four external
fours remain to supply at least fifteen incidences from
five external fives. A five with both outside points has
no internal four and therefore requires four external
incidences. There can be at most one such missing five,
since all five external missing fives permit at most sixteen
incidences. An external missing four with both outside
points would now have at most one incidence, giving at
most (3cdot4+1=13) total. Every external missing four
therefore has exactly one outside point. A five with both
outside points has only two four-subsets of that kind, so
it cannot be missing. Each remaining kind of external four
can extend to at most three external fives with one outside
point, giving at most twelve incidences. This contradicts
the required fifteen.

Thus the budget-43 projection has 31 open groups after these
five exclusions, including ((2,15)). The replay receipts
give pinned inputs. To test the arithmetic of the written
exclusion, run `python3 -B audit43-two-fourteen.py`.

From this directory, after the budget-43 stage, repeat the group
projection and the exact finite refinement as follows.

```sh
for group in 2,14 2,15 3,12 3,13 5,15 5,16; do
  out="$WORK/projected-${group/,/-}.json"
  if (ulimit -v 2500000; timeout 14 nice -n 10 \
       "$NODE" --max-old-space-size=256 "$WORK/enumerate-budget43.cjs" 43 "$group") > "$out"; then
    python3 -B "$WORK/refine-budget43.py" "$out" "${out/projected/refined}" --budget 43
  fi
done
```

[Projection receipt](budget43-first-replay.log).
[Written-case arithmetic receipt](budget43-two-fourteen.log).

## Streaming replay for at least five exceptional triples

The bounded C++ projection and exact refinement completed with
empty lists in ((5,17),(5,18),(5,20),(5,21)). Groups ((5,22))
and ((5,23)) reached their 11-second wall limits. For ((5,19)),
the C++ and Node projections each produced four scenarios.
Refining either projection gives the same 12 residuals byte for
byte, after 14 exact choices. The common file is
`refined-43-5-19.json`.

Each residual has (a=19,d=18,b=6,c=0), exactly five exceptional
triples, and at most three repeated missing exceptional triples.
The general score bound is (Sge 2L-8). A counterexample must
therefore have (L=4) and achieve equality. Exactly three
exceptional triples must be missing with full avoiding slices
of size five, since a fourth repeat is forbidden and a short
slice would give a strict improvement. All avoiding members
of ranks five through seven have positive score and are absent.
The full avoiding slice consists of exactly five members.

For each allowed repeat set, a possible avoiding trace (Q)
of rank at most four must satisfy two necessary conditions for
every repeat (T) with (Q
otsubseteq T): (Qcup T) has
rank at most four, and there is no source-containing chain of
length four above (Qcup T). The union of an avoiding member
from (Q) with the upper member of a comparable pair at (T)
would otherwise give an unavailable avoiding rank or a
three-member avoiding chain below that source chain. The
replay independently determines the repeat sets and computes
the chain heights in two ways. For all 12 cases the sum of the
permitted slice capacities is at most 48, including the five
full-trace members. The required avoiding count is at least
(219-43=176). This excludes ((5,19)).

The budget-43 projection now has 26 remaining groups. For the
streamed groups after the pinned stage:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$WORK/project-five-exceptional-43.cpp" -o "$WORK/project"
(ulimit -v 2500000; timeout 11 nice -n 10 "$WORK/project" 43 19) > "$WORK/projected-5-19.json"
python3 -B "$WORK/refine-budget43.py" "$WORK/projected-5-19.json" "$WORK/refined-5-19.json" --budget 43
(ulimit -v 2500000; timeout 22 nice -n 10 "$NODE" --max-old-space-size=256 \
  "$WORK/enumerate-budget43.cjs" 43 5,19) > "$WORK/independent-5-19.json"
python3 -B "$WORK/refine-budget43.py" "$WORK/independent-5-19.json" \
  "$WORK/independent-refined-5-19.json" --budget 43
cmp "$WORK/refined-5-19.json" "$WORK/independent-refined-5-19.json"
python3 -B exclude-budget43-five-nineteen.py
```

The receipts pin the
[streamed runs](budget43-stream-replay.log), [independent Node run](budget43-519-independent.log),
and [slice-capacity check](budget43-519-exclusion.log).

The serial streaming retry also produced empty projected and refined
lists for ((5,22)) through ((5,26)). All five C++ processes
exited zero under a 30-second limit, and the independent Python
rank scan and five/six refinement accepted every emitted list.
This exhausts all coarse groups with at least five exceptional
triples. There were 21 groups with two, three, or four exceptional
triples left at this checkpoint.

From the pinned stage, replay each of (a=22,ldots,26):

```sh
(ulimit -v 2500000; timeout 30 nice -n 10 "$WORK/project" 43 "$a") > "$WORK/projected-5-$a.json"
python3 -B "$WORK/refine-budget43.py" "$WORK/projected-5-$a.json" \
  "$WORK/refined-5-$a.json" --budget 43
```

[Streaming-tail receipt](budget43-stream-tail.log).

## Streaming projection for two, three, or four exceptional triples

The C++ projection accepts an exact exception count and an upper bound
on missing triples as two optional arguments. For such a group,
its base is the union of the full four-shadows of the designated
triples. The search enumerates every completion up to the label
stabilizer, retaining every feasible missing count (d) and
exceptional-missing count (e) for the Python refinement.

At a partial mask the exception count can only increase, so exceeding
the exact target prunes the branch. A nonpositive relaxed score
requires (bge20-4t-2c), and a missing six also requires (bge5).
The program takes the weaker minimum from the two values of (c).
Among the current five-degrees, it computes the minimum aggregate
deficit to bring that many fives to degree four. Each remaining
four can add only four incidences, so exceeding that total allowance
is also a safe prune. The prior triple-degree bound is unchanged.

The exact Python refinements of two controls matched the archived
Node results byte for byte, including all 18 and 36 residuals,
respectively. The legacy five-exception output also matched the
budget-43 ((5,19)) projection byte for byte.

```sh
python3 -B stage-budget43-projection.py "$WORK" --node "$NODE"
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$WORK/project-five-exceptional-43.cpp" -o "$WORK/project"
(ulimit -v 2500000; timeout 28 nice -n 10 "$WORK/project" 42 16 3 19) > "$WORK/control.json"
python3 -B "$WORK/refine-budget43.py" "$WORK/control.json" "$WORK/control-refined.json" --budget 42
cmp "$WORK/control-refined.json" refined-focus42.json
```

[Exact controls and source hashes](budget43-small-controls.log).

## Excluding two exceptional triples and fifteen four holes

Take (t=2,a=15). The score requires (b+2cge12). If (c=0),
the colex bound gives (12le ble13). The lower shadow of the
complement family (A) has at most 24 triples. A support of at
most six labels could give no degree-four shadow triple, so
the support has at least seven labels. Choose a label of minimum
positive degree (rle8). The same two-part shadow bound as
for ((2,14)) gives at least 25 shadow triples for (rge2).
Thus (r=1). Removing the sole four using that label leaves
14 fours. If those used at least seven labels, their shadow
would have at least 23 triples and the deleted four would add
three shadow triples containing its label. So those 14 fours
use at most six labels. Each shadow triple there has degree
at most three. The deleted four can raise the degree of only
one triple avoiding its label, and a triple containing it has
degree one. There cannot be twelve degree-four shadow triples.

If (c=1), then (10le ble11) by the missing-six bound.
Fix the missing six. Let (f) be the count of internal five
holes, and (a_i,b_i) the numbers of four and five holes with
exactly (i) outside points. The internal holes consume at
least (2f) fours. Each single-outside five hole needs three
single-outside four holes and each of those has at most three
such extensions, so (b_1le a_1). A double-outside five hole
needs at least one single-outside and at least two double-outside
four holes. A single-outside four has just one possible
double-outside five extension. Thus (b_2le a_1) and
(2b_2le4a_2). If (a_2le2), each double-outside five
requires at least two single-outside fours and (2b_2le a_1).
The total exterior incidence is bounded by
(3b_1+4b_2le4a_1+min(b_2,4)a_2).
The only surviving profile is
((b,f,a_1,a_2,b_1,b_2)=(10,5,5,0,5,0)).

In this profile all exterior incidence bounds are equalities.
A single-outside four hole has three extensions with the same
outside point, and all three must be missing. Remove that
outside point and let (T) be the internal triple from the
four. The three extending internal fours all contain (T).
Each needs two other internal triples producing four holes
with the same outside point. The three internal fours share
only (T) in pairs, so the six other triples are distinct.
This would require at least seven single-outside four holes.

Both cases contradict (t=2,a=15). The independent finite
[check](budget43-two-fifteen.log) replays the colex and exterior
counts with `python3 -B audit43-two-fifteen.py`. This leaves
20 previously unclosed budget-43 groups.

The first small-exception stream obtained empty refined lists for
((2,16),(2,17),(2,18),(3,14)), and ((3,15)).
This exhausts the two-exception groups. The ((3,16)) refinement
retained 24 rows. They have precisely the six upper-rank patterns
of the [earlier capacity argument](forty-one-omissions.md#six-masks-with-three-repeated-triples).
The extra value (d=19) changes only the number of missing triples.
The three exceptional slices still repeat, there are seven missing
fives and one missing six, and the chains and join constraints from
ranks four through eight are identical. The previous avoiding
capacities 53 for (L=4) and 68 for (L=5) are both below the new
required (219-43=176). Thus ((3,16)) is excluded.

The first projection for ((3,17)) finished, but its exact refinement
exceeded the 15-second cap. At this checkpoint there were 14 groups
remaining. Replay the pattern transfer with
`python3 -B check-budget43-three-sixteen.py`, and see the
[stream receipt](budget43-small-batch.log) for the individual
projector commands and hashes.

The exact refiner now caches the rank scan by four-hole mask, the
eligible sixes by the selected fives, and the repeat bound by its
exact inputs. The budget-42 controls remained byte identical.
The interrupted ((3,17)) refinement completed, giving 360
residual cases. Every one has the old three-repeated-triple
parameters (b=7,c=1), so (L=4) or 5 and the same score
bound as in the earlier capacity argument applies. The upper
chains and rank-five join requirements in these 360 rows were
rechecked, yielding capacities at most 57 for (L=4) and 68
for (L=5), both below 176. This excludes ((3,17)).

The remaining 13 projections and their exact refinements also
completed. Ten returned empty refined lists. The only remaining
nonempty groups were ((3,18),(4,17),(4,18)), with 180, 3, and
107 rows respectively. The optimized refiner and all bounded
commands are pinned in
[the cache replay](budget43-cached-refined.log) and
[the final projection sweep](budget43-small-cached-batch.log).
Run `python3 -B exclude-budget43-three-seventeen.py` to replay
the ((3,17)) capacity exclusion.
