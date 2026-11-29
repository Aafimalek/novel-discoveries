# One source and eight isolates require at least 36 larger omissions

This extends the [31-omission bound](thirty-omissions.md) for weak
ground-minimal height-six Frankl counterexamples with exactly one forcing
source and eight isolates. The proof uses written reductions and a
finite integer replay, not Lean. It does not rule out the entire
eight-isolate case.

Let d, a, b and c count the missing source-containing traces of ranks
3, 4, 5 and 6, respectively. Suppose d+a+b+c ≤ 35. Retain the
previous setup, including the forced ranks seven and eight and the
inequalities 3a ≤ 5d and b ≤ a.

## The score still applies

- Two missing sixes share at most one five and five fours. Each forces
  five missing fives and ten missing fours inside it; even one forces
  ten missing triples. This would spend at least 2+9+15+10=36,
  so c ≤ 1. When c=1, a,d ≥ 10 and b ≥ 5.
- If all four five-extensions of a present four are missing, the
  sixteen distinct single-replacement fours in the previous proof
  need at least 48 incidences with missing triples. The budget leaves
  at most 15 missing triples. Four triples can have degree four in
  those sixteen fours, and every other degree is at most two. Thus
  at most 38 incidences are possible. A present four extends to a
  present five, then to a present six as c ≤ 1.
- An exceptional triple (all five four-extensions absent) still has a
  present five-extension: otherwise at least ten fives and twenty
  distinct fours would be missing, forcing at least twelve missing
  triples. Likewise every trace of rank at most two still has a
  triple superset with a present chain of length five: the contrary
  would force at least fifteen missing fours and twenty-one missing
  triples as in the earlier argument.

The individual frequency-score estimates are therefore unchanged.
With t exceptional triples and e of them missing, if t ≤ 4 then
substituting the minimum L=4 into the score bound gives

    S ≥ 40 − 8e − 2b − 4c − 2(t−e).

Here S ≤ 0 is required by the counterexample hypothesis.

## Exact residual check

For t ≤ 4, retain only count tuples where the displayed lower bound
is nonpositive, and for each (t,a) keep the largest surviving d.
The colex shadow minima are the ones in the previous proof. With
at least five exceptional triples, choose any five, require a ≥ 15,
and overestimate d by 35−a. The inequality 3a ≤ 5d restricts these
latter groups to a ≤ 21. Altogether there are 24 groups.

As before, normalize one designated exceptional triple to {0,1,2},
generate its companion triples, and enumerate all sets of a missing
fours that contain the resulting upper shadow. The replay removes
duplicate starting shadows under permutations preserving this first
triple. Such permutations also biject the possible additional
fours and preserve all incidence and rank-five counts.

For a fixed completed set of missing fours, the sum of the d
largest triple degrees must reach 3a. Each extra four can increase
that sum by at most four, as it adds only four incidences in total.
The pruned replay skips a subtree only if its upper bound is
strictly below the target 3a and cannot increase the recorded group
maximum. Twenty-three groups are already strictly below the target.

The only equality has t=3, a=13 and d=15. Up to the normalization
used in the replay it occurs at one four-mask, 240518398191 (indices
in increasing numerical order of the rank-four trace masks).
The top 14 triple degrees sum to 37, so no smaller d works.
For this group, the budget and the score require b=6, c=1 and e=3.
But only four rank-five traces contain at least four missing fours
(their masks are 31, 47, 79, 143). A missing five must contain at
least four missing fours, so b=6 is impossible.

Run `node replay-thirty-five.cjs`. It verifies the group maxima,
the residual mask, and its rank-five obstruction. The first
unexcluded budget is 36. In particular, the prior low-rank
chain proof by itself does not cover budget 36.
