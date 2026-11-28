# Lean-checked finite Singer-flag coexistence lemma

Lean 4.36.0 verifies that two active variables (possibly the same)
in the canonical order-three Singer flag can coexist in a reduced
quadrangle support exactly when they are not an incident point-line
pair. Lean also verifies that each active singleton occurs. The
certificate uses 27 concrete quadrangles and ordinary kernel
`decide` checks, not native evaluation.

The [written circuit consequence](SINGLETON-STAR-ARGUMENT.md) is a
search restriction: if two monotone outputs have disjoint quadrangle
hits and both accept singleton inputs, the two singleton sets form an
incidence star. This does not prove any gate lower bound. The target
56-gate theorem is not solved. This is a local project artifact, not
an upstream submission or a payout claim.

```sh
sha256sum -c SHA256SUMS
mkdir replay && tar -xzf singer-flag-source.tar.gz -C replay
(cd replay/finite && python3 check.py)
# Use the pinned Lean 4.36.0 at the next command.
cd replay/lean
export LEAN_PATH="$PWD"
while read -r m; do lean -j1 -M1100 -DwarningAsError=true -R "$PWD" -o "$m.olean" "$m.lean" || exit 1; done < compile-order.txt
```

The connected endpoint prints only standard axioms in `axioms.log`.
