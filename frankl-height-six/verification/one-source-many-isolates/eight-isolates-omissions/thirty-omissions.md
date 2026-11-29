# The one-source, eight-isolate case requires at least 31 larger omissions

This extends the [27-omission bound](README.md) for a weak ground-minimal
Frankl counterexample of height at most six with exactly one forcing source
and eight isolates. It excludes budgets through 30 by written reductions
and a finite integer replay, not by Lean. The rest of the case is open.

Let (d,a,b,c) count omissions at ranks three through six. Assume
d+a+b+c ≤ 30. Use the notation and score identity in the previous proof.

## Extending the chain argument

The closure inequalities 3a ≤ 5d and b ≤ a still apply. One missing
six forces at least five missing fives, ten missing fours and ten missing
triples. Two different missing sixes share at most one five-subtrace,
so they would force at least nine missing fives combined. Together with
the ten fours and ten triples forced by just one six, this spends at
least 31 holes. Hence c ≤ 1, and if c = 1 then a,d ≥ 10 and b ≥ 5.

A present four A cannot have all four five-extensions missing. As in the
previous proof this would force all sixteen fours A−{i}+{x} to be missing,
for i in A and x outside A. The four missing fives and sixteen missing
fours would leave at most ten missing triples. Count incidences with
these **sixteen specific fours**. Each triple contained in A lies in
four of them, and each triple with two elements of A and one outside
lies in two. All others lie in none. At most ten missing triples thus
give at most 4·4 + 6·2 = 28 incidences. But the sixteen missing fours
need at least 48, a contradiction. A present five has a present six
extension since c ≤ 1.

For an exceptional triple T (all five four-extensions absent), the
previous proof shows that ten missing five-extensions would force at
least twenty distinct missing fours. The inequality 3a ≤ 5d then gives
d ≥ 12, so the budget is exceeded. Thus an exceptional triple still
has a four-member present chain strictly above it, and a nonexceptional
triple has a five-member chain. The previous argument for traces of
rank at most two needed 15 missing fours and 21 missing triples if
such a trace had no triple superset with a present chain of length
five. That also exceeds 30. All the per-trace frequency-score
bounds from the previous proof therefore apply unchanged.

## An incidence test for the residual tuples

Given a proposed set M of a missing fours, give each triple degree
equal to the number of fours of M containing it. Any d missing triples
supply at most the sum of the d largest degrees. If this maximum is
below 3a, the proposed M is impossible.

If there are at least five exceptional triples, take any five of them.
By the same complementary colex shadow bound as before, a ≥ 15.
The case c = 1 would then cost at least 15+10+5+1 = 31, so c = 0.
By 3a ≤ 5d and the budget, a ≤ 18 and d ≤ 30−a.
For each a from 15 to 18 the replay exhausts candidates M containing
the upper shadow of some five triples and rejects each with d = 30−a,
which also rejects smaller d.

Otherwise let t≤4 be the number of exceptional triples and let e count
the missing ones. As before, 8−2e≥0. Using L≥4 in the score yields

    S ≥ 40 − 8e − 2b − 4c − 2(t−e).

If the right-hand side is positive, the tuple contradicts S≤0.
For all remaining tuples the replay projects onto the distinct
(t,a,d) values and rejects each by the same incidence test,
enumerating candidates M with the shadow of t exceptional triples.

In both runs the enumeration is exhaustive: relabel one selected
exceptional triple as {0,1,2}, the smallest triple bitmask. Choose
all further triples in increasing order, pruning only when the
growing union of their shadows already exceeds a. Then add every
possible set of extra fours so that the resulting M has size a.
Discarding which exceptional triples were missing only weakens the
test. The residual tuples have t≥3, so normalization never needs
a designated triple from an empty family.

Run `python3 replay-thirty.py`. It checks 19 (t,a,d) groups and gives
a strict incidence contradiction in each. The first unexcluded
omission count is 31. The seven-isolate frontier and the general
height-six conjecture are unchanged.
