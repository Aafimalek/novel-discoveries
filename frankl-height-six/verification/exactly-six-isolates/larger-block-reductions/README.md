# Further reductions at six isolated points

For a weak ground-minimal height-six counterexample with exactly six
isolates and at least two forcing sources:

1. The [multileaf argument](MULTILEAF-REDUCTION.md) rules out any
   nonunary source star using the checked raw-fiber lemmas and an
   explicitly cited Isabelle/HOL-certified FC classification.
2. The [deficit proof](DEFICIT-BOUND.md) gives maximum deficit at most
   five, so no block has more than seven sources.
3. The exact labeled census for four through eight sources, restricted
   to linear systems containing a block of size at least four,
   checked 204,345 designs. The whole-source block at each order is
   handled by the FC argument; all other designs failed the sound
   cardinality recurrence. This is a C++ calculation, not a Lean
   enumeration.

Together with the [earlier pair and triple exclusion](../unary-pair-triple-exclusion/README.md),
the remaining multiple-source case has unary stars, at least nine
sources, maximum deficit 2–5, and a block of size 4–7. One source
remains a separate case. These results do not settle height six.

Plain Lean 4.36.0 verifies the numerical FC implication, the local
allocation table and list cap up to budget eight, and the split-group
boundary arithmetic. The underlying graph and family deductions,
the imported FC classification, and the full reduction are not
formalized in Lean.

```sh
sha256sum -c SHA256SUMS
g++ -std=c++17 -O2 -Wall -Wextra -Werror replay.cpp -o replay
./replay
# With the compiled Mathlib module paths configured:
lean -j1 -M2500 -DwarningAsError=true -o SixDeficitArithmetic.olean SixDeficitArithmetic.lean
```
