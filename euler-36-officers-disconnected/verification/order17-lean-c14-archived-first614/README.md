# Euler C14: exact archive checked through 614 learned steps

Lean 4.36.0 verified `Euler.C14.Production.exactArchiveThrough9439`
from the [checked 604-step checkpoint](https://github.com/Aafimalek/novel-discoveries/tree/73ecbbdfbbc60a5b7c8b3f3e28e40a7da97467e5/euler-36-officers-disconnected/verification/order17-lean-c14-archived-first604).
The checked band consists of nine contiguous proof slices, ten exact new
learned clauses through raw LRAT ID 11657, and 1,549 hint occurrences.
The aggregate checks the connected prefix, not merely nine independent
leaf computations. The axiom audit and exact receipts record
`propext`, `Classical.choice` and `Quot.sound` only.

The attached source archive contains the pinned replay driver, generator,
source slices and aggregates. Replay against the prior checked C14
closure, its source/object/audit manifests and the same sorted DIMACS
and LRAT bytes. Its original input identities are pinned by the generator.
The aggregate runner reuses checked leaves only if their source, object,
axiom receipt and input-closure hashes match.

This advances C14 from 604 to 614 of 5,085 steps. It does not check
the empty clause or give the full Euler lower bound in Lean. Next raw
ID 11658 has 681 hints, so it is separated for a factored replay.
