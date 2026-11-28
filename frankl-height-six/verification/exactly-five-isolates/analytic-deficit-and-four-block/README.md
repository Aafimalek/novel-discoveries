# Five-isolate Frankl case: four-blocks excluded

This gives a shorter proof of the [already established deficit-at-most-two result](../theorem-note.md) for the multiple-source, exactly-five-isolate branch. The old proof used a finite search over partitions and orders after proving upper bounds on the order. The [group-allocation proof](ALLOCATION-PROOF.md) instead uses a bounded budget of excess vertices in disjoint classes of triples. The allocation proof alone does not restrict the remaining deficits 0, 1, or 2. A separate [four-block proof](EXCLUDE-FOUR-BLOCK.md) rules out blocks of size four, including the boundary case with four sources. Thus only pair and triple blocks remain for multiple sources; this does not exclude those cases.

The proof still uses the existing witness, signature, and incidence bounds. Lean verifies the local allocation table, the cap for an arbitrary list of class budgets summing to at most five, and the numerical reduction to the sole small boundary case. It separately checks the contradictory numeric bounds in the two mixed-omission cases of the four-block proof. The application of those bounds to the actual pair design and the boundary-case rejection are written, not end-to-end Lean.

With the Mathlib module paths configured for Lean 4.36.0:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2500 -DwarningAsError=true -o AllocationCaps.olean AllocationCaps.lean
```

The strict receipt reports only standard axioms; the finite allocation table is axiom-free.
