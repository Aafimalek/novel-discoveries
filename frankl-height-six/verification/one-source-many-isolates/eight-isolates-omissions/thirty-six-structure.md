# The first remaining eight-isolate budget forces a pair star

Continue the [35-omission exclusion](thirty-five-omissions.md). Under the
same weak ground-minimal, height-six, one-source and eight-isolate
hypotheses, if exactly 36 larger traces are missing, then up to
relabelling there is a pair Q such that:

- The missing fours are exactly the 15 fours containing Q.
- There are no missing fives or sixes.
- The missing triples consist of the six triples containing Q and
  exactly one of the two other triples in each missing four.

This is a restriction on a potential counterexample, not an exclusion
of the 36-omission budget. It is not checked in Lean.

## Chain checks at budget 36

Two missing sixes would require equality in the 36-hole lower bound
from the previous proof. They would have exactly five missing fives
and ten missing fours each, and share one missing five and five
missing fours. In a fixed missing six, every one of its ten missing
fours must be in two of the five missing fives to supply the required
twenty incidences. They are thus the ten pairwise intersections of
the five missing fives. The common missing five contains only four
of these intersections (the ones involving it). It cannot contain
the five required common missing fours. Hence c ≤ 1 still.

A present four without a present five-extension still requires the
sixteen single-replacement fours and four missing fives. At most
sixteen missing triples are available, yielding at most
four times four plus twelve times two, or 40, of the required 48
incidences. The argument that an exceptional triple has a present
five-extension also still applies.

Only the low-rank chain check can fail at this budget. If a trace
of rank at most two has no triple superset with a present chain of
length five above or including the triple, extend that trace to
a pair Q. All six triples and all fifteen fours containing Q must
be missing. Each such four requires one more missing triple,
distinct for each four since its union with Q is that four.
This spends all 36 holes and gives precisely the asserted form.
If this obstruction is absent, all the hypotheses for using the
previous frequency score remain in place.

## Exact residual check

Use the same normalized shadow search and frequency filter as in the
previous proof, but with budget 36. The replay checks 28 projected
groups. For each of the 14 normalized four-masks reaching the
triple-incidence threshold, compute the least number of missing
triples needed to supply the threshold, and the count of fives
that could possibly be missing (at least four sub-fours missing).

If the total number of exceptional triples is at most four, the
budget, those two counts and the old nonpositive-score filter are
incompatible for all residual masks. The replay tests every smaller
triple count down to the proven threshold and both values of c.

In the remaining branch, where there are at least five exceptional
triples, the only residual mask consists of all 15 fours above a
fixed pair, and it requires at least 21 missing triples. Equality
spends the full budget. Among triples of positive incidence degree,
the six triples containing Q have degree five and thirty other
triples each have degree one. The target of 45 incidences with 21
missing triples therefore needs all six degree-five triples and
15 degree-one triples. Each of the 15 fours needs one of the latter,
which gives exactly the asserted missing-triple pattern.

Run `node replay-thirty-six.cjs` for the complete finite replay.
The source-avoiding family and the frequency constraints with this
pair-star pattern require a new argument.
