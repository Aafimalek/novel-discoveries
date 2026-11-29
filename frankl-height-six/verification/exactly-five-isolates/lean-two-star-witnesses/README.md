# Lean-checked two-star witness construction and disjointness

These two modules verify a bridge used by the
[written exactly-five-isolate proof](../complete-exclusion/README.md).
Starting with a true relative omission of a nonempty set of isolates
from a canonical pair maximum, Lean verifies that the raw member exists,
preserves its omitted-star label, and still contains the selected anchor
leaves when their sources are outside that label. The raw member is not
ground, a single-point avoiding maximum, a source witness, or a canonical
pair maximum. It uniquely determines its pair maximum and removed hole.

The companion module verifies the cardinality of the finite witness
image and its disjointness from the canonical pair and source witness
classes and the mixed one-star witness image. These are not yet combined
into the enlarged pair-fiber lower bound. Isolate-only atom selection,
the profile bootstraps, and the full exactly-five exclusion are not
end-to-end Lean results.

Using Lean 4.36.0 and the existing compiled mixed witness, pair atom,
rank-two and transitive prerequisite modules on LEAN_PATH:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2500 -DwarningAsError=true -o FranklRawPairHoleDistinct.olean FranklRawPairHoleDistinct.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -M2500 -DwarningAsError=true -o FranklRawPairHoleFinite.olean FranklRawPairHoleFinite.lean
```

Both strict compiles exited zero. All the printed audits list only
`propext`, `Classical.choice` and `Quot.sound`.
