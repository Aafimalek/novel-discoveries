# Euler C14: the 681-hint row is Lean-checked

Lean 4.36.0 verifies `exactArchiveThrough9440ViaPolarity`, extending
the [checked prefix through 614 clauses](../order17-lean-c14-archived-first614/README.md)
by the exact raw LRAT row ID 11658. This row has 22 target literals,
680 unit steps and a final conflicting hint. The replay split the
row into 83 explicit polarity segments and then composed and attached
them into the checked archive.

The count is now **615 of 5,085** learned steps of the connected
C14 archive, not a terminal contradiction or the full Euler
lower bound. The axiom audit uses only Lean's standard axioms.

The source packet contains the exact generated modules and input
identity pins, the sequential resumable runner and the verified
attachment source. Reproduce with the earlier checked source and
object closures on Lean's module path. The audit packet includes the
individual source/object/log digests and the final attachment receipt.
