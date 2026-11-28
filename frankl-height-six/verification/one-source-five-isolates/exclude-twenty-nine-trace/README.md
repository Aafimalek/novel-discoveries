# Frankl height six: the one-source, five-isolate branch is excluded

The [trace census](../README.md) left two patterns in a possible weak
ground-minimal height-six counterexample with exactly one forcing
source and exactly five isolates. The [30-trace proof](../exclude-thirty-trace/README.md)
excluded the tied-isolate pattern. The independently audited
[29-trace proof](EXCLUDE-TWENTY-NINE-TRACE.md) excludes the last
two-majority pattern. Together they close this branch in the written
argument, using the exact census and its stated dependencies. This is
not a proof for multiple sources with five isolates or for general
height six.

The reusable step counts how disjoint leaf omissions overlap in two
height-two union-closed families. It works for unequal leaf supports
and for arbitrary leaf count. The diagnostic enumeration reproduced all
478,555 ordered family pairs on one to five leaves, with equality
examples at each size; it is not a premise of the proof.

## Lean scope and reproduction

`OverlapCount.lean` checks that shared representatives from disjoint
omission groups yield enough distinct unions, given the representatives
and their indicated membership properties. Lean also checks that the
overlap and frequency inequalities imply the final contradiction. The
steps obtaining those hypotheses from the full trace profile, and the
combined one-source exclusion, are not yet formalized.

```sh
sha256sum -c SHA256SUMS
python3 audit.py
# Using Lean 4.36.0 with the Mathlib module paths configured:
lean -j1 -M2500 -DwarningAsError=true -o OverlapCount.olean OverlapCount.lean
```

The strict log reports only standard axioms: `propext`,
`Classical.choice` where needed, and `Quot.sound`.
