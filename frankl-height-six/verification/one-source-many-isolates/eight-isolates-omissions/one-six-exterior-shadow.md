# Exceptional-triple shadow around one missing six

Under the [budget-45 assumptions](forty-five-projection.md), fix a
missing six `S`. Call a four exterior if it meets the complement of `S`.
For `t` triples with every four-extension missing, the number of exterior
four holes is at least the following.

| `t` | 0 | 1 | 2 | 3 | 4 | ≥5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Exterior four holes | 0 | 2 | 4 | 6 | 8 | 9 |
| Total four holes | 10 | 12 | 14 | 16 | 18 | 19 |

An exceptional triple inside `S` requires the two fours obtained by
adjoining each outside point. These pairs of fours are disjoint for
distinct internal triples, since each four has a unique internal triple.
If there is exactly one exterior exceptional triple, all five of its
four-extensions are exterior. They meet each internal pair in at most
one four, since the exterior triple contains a fixed outside point.
If there are at least two exterior exceptional triples, their five-element
sets of extensions intersect in at most one element. The three cases
give lower bounds of `2t`, `t + 4`, and `9`, respectively. For `t ≥ 5`
it is enough to select five exceptional triples. Add the ten internal
missing fours forced by the existence of a missing six.

In particular, the groups with `t = 3` and 12–15 missing fours can only
have zero missing sixes. At `t = 4`, a missing six also requires at least
18 missing fours. These cuts are written reductions. They leave the
zero-six branch of the affected groups open.

Run `python3 -B check-one-six-exterior-shadow.py` to independently find
the same exterior minima by exhaustive eight-label enumeration. The
[log](budget45-one-six-exterior-shadow.log) records the exact check.
