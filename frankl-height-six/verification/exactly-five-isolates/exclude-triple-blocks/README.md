# Five-isolate Frankl case: triple blocks excluded

The [audited written proof](EXCLUDE-TRIPLES.md) excludes all triple
blocks from the multiple-source, exactly-five-isolate branch of a weak
ground-minimal height-six counterexample. Together with the [earlier
deficit-and-four-block proof](../analytic-deficit-and-four-block/README.md),
this leaves only designs whose omitted-star blocks are all ordinary
pairs. It does not exclude those all-pair designs or settle general
height six.

The proof separates disjoint triples, overlapping triples, and the
three-source boundary. It uses intersections of small lists of possible
isolate omissions and lifts them out of linked-coordinate pair fibers.
The boundary uses a direct frequency score on the five actual isolates.

## Lean scope

`TripleLists.lean` checks the 441 ordered strong-list comparisons
(using integer masks for subsets of a five-element set), the
six-into-five pigeonhole step used for weak lists, and the arithmetic
of the boundary frequency score. The atom-to-list construction,
raw lifting and full case assembly are written, not verified end to
end in Lean. See the exact axiom audit in `strict.log`.

With the Mathlib paths configured for pinned Lean 4.36.0:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2500 -DwarningAsError=true -o TripleLists.olean TripleLists.lean
```
