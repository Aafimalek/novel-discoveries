# One forcing source and five isolates: two necessary trace profiles

This reduction concerns a proposed weak minimum-ground counterexample of height at most six with exactly one forcing source and five isolates. It uses a written proof and exact C++ enumeration, not Lean. It does not rule out this branch or settle the height-six conjecture.

Let `I` denote the five isolates, `P` the isolate traces of the source-containing sets, and `B` the source-avoiding family. Every source-containing set contains all the leaves, so its trace determines it. Write `p=|P|`, `b=|B|`, and `L` for the number of leaves. As in the [four-isolate reduction](../exactly-four-isolates/theorem-note.md), the co-isolate tops put all four-subsets and the full set into `P`; a below-half isolate exists in `P` and is labeled zero. The full avoiding top and `L` co-leaf tops have trace `I`. The ground size is `L+6`, so `L≥7` by [the 12-element theorem](https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf): adding the empty set converts the weak all-at-most-half inequalities into strict below-half inequalities.

## Finite exclusions

The checker decides optional traces in descending order. When a trace is added, its union with each selected trace is already decided unless the union is the added trace itself. This exhausts all union-closed candidates with the required tops. The pair cap and [single-coordinate repair](../at-least-five-isolates/multiple-repair.md) are unchanged; they reproduce the four-isolate control (106 eligible, 105 pair exclusions, one repair).

Call a trace `T` safe when `T∪R∈P` for every `R∈P`; every trace found in `B` is safe. Let `h(T)` be the longest chain of `P` traces starting above or at `T`. A chain in the exact `T` slice of `B` can be followed by such a chain of source-containing sets. Thus the slice has height at most `6−h(T)`. In particular `h=6` forbids the trace, `h=5` caps its count at one, and `h=4` caps it at `L+1`: in the latter case the leaf-coordinate slice is union-closed and has height at most two; its distinct proper members are incomparable and have union equal to the top in each pair. Their omissions relative to that top are therefore disjoint nonempty sets.

For each four-subset `J⊂I`, give trace `T` score `2|T∩J|−4`. Summing the four frequency inequalities gives total `B` score at most `D=Σ(i∈J)(p−2f_P(i))`. The full traces contribute at least `4(L+1)`. If all safe, nonforbidden negative-score traces have `h=4` or `h=5`, let `E` and `A` be the sums of their respective score magnitudes. Discard other nonnegative contributions to obtain the lower bound `(4−E)(L+1)−A`. If `E≤4` and `8(4−E)−A>D`, the candidate is impossible. These five tests remove 317 of the 331 candidates left by the earlier rules.

The six equality candidates have `P` equal to the cube minus a singleton `{x}` and two pairs through `x`. On `J=I\{x}`, the values are `D=−8`, `A=8`, `E=4`. The four negatively scored `h=5` traces are exactly the singletons of `J`. Tightness forces all four to occur in `B` and excludes any positively scored nonfull trace. The union of three of those singleton-trace members has a positively scored three-element nonfull trace, a contradiction.

## Survivors and parity

The census finds 1,405,050 union-closed candidates, of which 147,359 have the required low labeled isolate. The pair cap excludes 146,289; the single-coordinate repair excludes 739 more. After the weighted and equality cuts, eight labeled trace families remain in two classes:

1. The full cube minus `{x}`, `{y}`, and `{x,y}`. Here `p=29`, with frequencies `(14,14,16,16,16)`. Smaller-ground minimality requires a strict majority in `B`; only `x,y` can have one, and their maximum doubled surplus is one, forcing odd `b`. If just one has a majority, every other point has doubled deficit at least one and single-coordinate repair applies. Both must have surplus one.
2. The full cube minus `{x}` and `{x,y}`. Here `p=30`, with frequencies `(14,15,16,16,16)`. Only `x` can have a majority, with doubled surplus at most two. Odd `b` gives surplus one and every other point has deficit at least one, so repair applies. For even `b`, `x` has surplus two and `y` must tie; otherwise all other deficits are at least two and the same repair applies.

See [the conditional two-insertion repair](HOLE-ORDER.md) for additional necessary restrictions on actual leaf sets. These profiles have not been lifted to actual counterexamples.

## Reproduce

```sh
sha256sum -c SHA256SUMS
g++ -std=c++17 -O2 -Wall -Wextra -Werror census.cpp -o census
./census
```
