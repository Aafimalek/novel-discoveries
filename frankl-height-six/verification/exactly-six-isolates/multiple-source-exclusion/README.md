# Six-isolate Frankl case: multiple sources excluded

The [audited written argument](EXCLUDE-UNARY-LARGER-BLOCKS.md) closes the
remaining larger-block designs with exactly six isolates and at least
two unary forcing sources. Together with the [nonunary, deficit,
and small-design reductions](../larger-block-reductions/README.md)
and the [pair-and-triple exclusion](../unary-pair-triple-exclusion/README.md),
it rules out every multiple-source configuration in this structural case.
Zero sources is covered by the cited small-ground result. Exactly one
forcing source remains open here; neither general height six nor Frankl's
conjecture is settled.

The written proof splits the quotient rank contributed by exterior
mate links, then counts extra proper deletions from exterior blocks.
For source orders 9–53, the independent exact integer replay checks
20,678 parameter rows with minimum positive cap margin 2 in each rank
regime. The large-order inequalities are written proofs.

```sh
sha256sum -c SHA256SUMS
python3 replay.py
```

The included Lean source is an **uncompiled draft** of the finite
arithmetic check. No new Lean certification is claimed in this release,
and the structural argument is not formalized end to end.
