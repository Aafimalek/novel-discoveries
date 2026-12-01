# Budget 45 with at most one missing six

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 45 omitted
source-containing traces of rank at least three. Write a, b, c, and d
for the counts of missing fours, fives, sixes, and triples, respectively.
Let t be the number of triples whose five four-extensions are all missing.
The projection uses t = 5 to include all cases with at least five such triples.

## One missing six

Fix a missing six S. Let f of the missing fives lie within S. By the
[incidence bound](forty-two-structure.md#two-missing-sixes), f is 5 or 6.
Each missing five needs at least four missing fours below it. Each
internal four is contained in exactly two internal fives. Counting
these incidences gives at least 2f internal missing fours, hence
at least 10 if f = 5 and at least 12 if f = 6.

Write a1 and a2 for the counts of missing fours meeting the two-point
complement of S in one or two points, and b1 and b2 for the analogous
counts of missing fives. A one-outside missing five needs at least
three one-outside missing fours, and each of those fours is contained
in at most three such fives. Hence b1 ≤ a1. A two-outside missing five
needs at least four exterior missing fours. Each exterior missing four
lies in at most four missing fives of either kind combined. Consequently
3b1 + 4b2 ≤ 4(a1 + a2), and 4(b1 + b2) ≤ 5(a1 + a2).
For f = 5 this gives 4b ≤ 5a − 30. For f = 6 it gives the stronger
4b ≤ 5a − 36.

## Projection

The independent arithmetic stage and the pinned JavaScript producer agree
on the 55 coarse groups for c ≤ 1. The [earlier degree and shadow
cuts](forty-three-projection-reductions.md#projection-groups-and-the-one-exceptional-triple-case)
formerly left the group (t, a) = (1, 17) at budget 45. Its only possible
rank counts are (a, b, c, d) = (17, 14, 1, 13). The new exterior cap
excludes this tuple because 4 × 14 + 30 = 86 > 85 = 5 × 17.

The [42-group input ledger](budget45-remaining-groups.json) records this
stage before exact projection. See the [current status](README.md#current-lower-bound)
for groups excluded by later checks. The full 45-omission exclusion remains
open.

```sh
python3 -B check-budget45-one-six.py
python3 -B stage-budget43-projection.py "$WORK" --node "$NODE" --budget 45
cmp "$WORK/budget45-remaining-groups.json" budget45-remaining-groups.json
```

Use a fresh WORK directory and the Node 26.13.1 executable pinned in the
[replay log](budget45-projection-stage.log).
