# Four small three-exception groups at budget 45

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 45 missing
source-containing traces of rank at least three. Exactly three triples
cannot have all their four-extensions missing when the number `a` of
missing fours is 12, 13, 14, or 15.

By the [missing-six reductions](forty-five-projection.md), the count `c`
of missing sixes is at most one. For three exceptional triples the
[score bound](forty-three-projection-reductions.md#projection-groups-and-the-one-exceptional-triple-case)
implies `0 ≥ 40 − 8 × 3 − 2b − 4c`. Thus `b ≥ 6` even when `c = 1`, and
`b ≥ 8` when `c = 0`.

Relabel one of the three exceptional triples to `{0,1,2}` and enumerate
every choice of the other two. All fours in the union of their shadows
are missing, so complete each union to the prescribed total `a` in
every way. Repeated completions do not affect the upper bound. Every
missing five needs at least four missing fours below it. The exact
enumeration found maximum numbers of eligible fives `0, 4, 4, 5` for the
four values of `a`, all strictly below six.

The independently staged C++ projection and integer-mask refiner also
returned no cases for all four groups. These are computations supported
by the written score and shadow reductions. Thirty-two budget-45 groups
remain after the [six two-exception exclusions](forty-five-two-exception.md).

```sh
python3 -B check-budget45-three-small.py
# From the fresh WORK stage in forty-five-projection.md:
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$WORK/project-five-exceptional-45.cpp" -o "$WORK/project45"
for a in 12 13 14 15; do
  "$WORK/project45" 45 "$a" 3 "$((38-a))" > "$WORK/projected-45-3-$a.json"
  python3 -B "$WORK/refine-budget45.py" "$WORK/projected-45-3-$a.json" \
    "$WORK/refined-45-3-$a.json" --budget 45
done
```

The [replay log](budget45-three-small.log) records both checks and hashes.
