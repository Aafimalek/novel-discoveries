# Six isolates: unary pair-and-triple designs excluded

The [audited mathematical proof](EXCLUDE-UNARY-PAIR-TRIPLE.md) rules out a
weak ground-minimal height-six counterexample with exactly six isolates,
at least two forcing stars, all unary, and only pair and triple omitted blocks. It allows
arbitrary overlaps among triples and arbitrary source count. The result
uses the [prior finite design census and quotient argument](../unary-linear-triples/README.md)
for small source counts, the prior all-pair result, and a new count for
larger systems. One source, nonunary stars, and blocks of order at least four remain
outside this proof.

Plain Lean 4.36.0 checked the finite arithmetic for each order 9 through
53, with an 8-unit margin in the cap comparison. All 45 closed row
certificates are axiom-free. The independent Python replay counted 12,375
admissible parameter triples and confirmed minimum margin eight. The
matching quotient, exterior-block witness estimates, and connection to
the original family are written mathematical arguments, not Lean-checked
end to end.

```sh
sha256sum -c SHA256SUMS
python3 replay.py
lean -j1 -M1500 -DwarningAsError=true -o SixOverlapFinite.olean SixOverlapFinite.lean
```
