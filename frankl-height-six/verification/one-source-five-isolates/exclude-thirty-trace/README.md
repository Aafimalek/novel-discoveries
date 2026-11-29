# Frankl height six: one of the two five-isolate profiles excluded

The [earlier five-isolate census](../README.md) reduced the one-source branch to two profiles. The [independently audited written proof](EXCLUDE-THIRTY-TRACE.md) rules out the 30-trace profile by a join-irreducible deletion argument and a shared leaf budget. It leaves the 29-trace profile open. It does not affect the multiple-source five-isolate cases or solve the full height-six problem.

## Pressure on the remaining 29-trace profile

Here both marked isolates x and y have doubled surplus one. No join-irreducible member containing both can exist: deleting it reduces each surplus to zero, while the other deficits remain nonnegative, contradicting smaller-ground minimality. The deletion leaves a nonempty family because any forcing leaf occurs in all 29 source-containing members, so the ambient weak half bound implies b≥29.

As a consequence every member with flag 11 is a union of flag-10 and flag-01 members below it: decompose into irreducibles, collect one or more with each of the two flags, and absorb any flag-00 constituents into either group. The empty isolate trace is forbidden by the six-member source chain starting there, while all nonempty traces on just x,y are missing from the source-containing profile and hence unsafe. Consequently every avoiding member meets a high isolate, and high-isolate doubled deficits are at least three.

For one fixed high isolate a, inclusion–exclusion with the two other highs gives a lower bound L+4 on the number of avoiding members whose only high is a. A union between the two other one-high fibers improves this to L+5. Each of the three fibers therefore contains a flag-11 member (otherwise at most one of the exclusive flags occurs and the height-based cap is L+2). Its flag-10 and flag-01 constituents must be in the same one-high fiber, so each high pair is realized with at least flags 10, 01, and 11. This gives the stronger lower bound L+7 per one-high fiber. In particular each has at least two 11 members, since with a unique one the shared leaf-omission bound would give at most L+4.

These are necessary conditions, not an exclusion. The proof of the 30-trace result uses its specific two-distinct-10-subsets property to bound the 11 slice by one, which has not been obtained for the remaining branch.

## Lean-checked supporting lemmas

`JoinDeletion.lean` checks that removing an irreducible member preserves union closure and that every point in a member belongs to some irreducible member below it. These two facts support the deletion argument; the profile-specific two-deletion repair, fiber bounds, and final contradiction have not been formalized. The strict receipt shows only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

With the Lean 4.36.0 mathlib module paths configured:

```sh
sha256sum -c SHA256SUMS
lean -j1 -M2500 -DwarningAsError=true -o JoinDeletion.olean JoinDeletion.lean
```
