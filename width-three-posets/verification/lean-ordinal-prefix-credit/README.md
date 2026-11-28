# Width three: ordinal-prefix anchor credit

The [written argument](ordinal-block-credit.md) gives a block-propagation
criterion using at most two maximal elements of the preceding ordinal
prefix. It includes an unbounded ladder example not covered by the
earlier chain-prefix tests for the same branch.

Pinned Lean 4.36.0 checks the fixed-anchor arithmetic: the two-maxima
rank baseline, existence of fixed prefix anchors across all the given
rankings, and the lower bound on prefix credit at a positive head.
The actual poset structural assembly is written only; it is not an
unrestricted width-three theorem or an end-to-end formalization.

```sh
sha256sum -c SHA256SUMS
lean -j1 -M600 -DwarningAsError=true -o OrdinalPrefixCreditDraft.olean OrdinalPrefixCreditDraft.lean
```

Warnings as errors; exit zero, only `propext` and `Quot.sound`.
