# 318 unordered quadrangle witness cases at the normalized Singer flag

**Written reduction and exact finite orbit replay, not a gate bound or new Lean result.** This concerns the [normalized 56-gate target](../../NormalizeGap17744.lean) of two outputs with the same gate list, both accepting all 45 retained incidence pairs and with disjoint, nonempty quadrangle hit families. It complements the [support characterization](../singer-full-support-complex/README.md).

A normalized instance permits choosing one quadrangle Q hit by the first output and another R hit by the second. They are distinct; disjointness implies the opposite output rejects the chosen hit in each case. The incidence-preserving relabeling transport in the prior Lean proof preserves both output evaluations under parallel renaming, both gate counts, the shared list and monotonicity. Fixing the flag preserves the erased inputs. It preserves the positive set and transports the whole quadrangle hit family, not just the chosen witnesses. Also swapping the two circuits preserves the normalized hypotheses and the claimed size bound, since monotonicity is a property of the shared gate list and equal gate lists have equal size. Thus it suffices to condition on one representative of each unordered geometrical witness orbit, assigning the two hits to fixed opposite outputs as needed. The global disjoint-hit condition must still be retained in every subcase.

## Exhaustive flag group

Fix the ordered frame of points (0,1,2,5), a quadrangle whose first two points determine the flagged line 0. The constructive replay obtains all the remaining labels by joins of pairs of already known points and intersections of pairs of already known lines. Its recipe has 22 steps. Every type-preserving flag automorphism must have one of the ordered quadrangle images enumerated: the first point is 0, the second lies on line 0, and the last two can be ordered freely in that target quadrangle. It must then follow the recipe, so there is at most one extension per image. Conversely all 108 candidates give distinct point and line permutations preserving every incidence and fixing the flag. The replay checks closure under all compositions.

The group acts on 234 quadrangles and 6,754 extendable reduced profiles. The replay gives seven single-quadrangle orbits, 142 reduced-profile orbits, 582 ordered distinct-witness orbits and 318 unordered ones rather than 27,261 raw unordered pairs. It double-checks the witness orbit totals by Burnside's lemma: an element with f fixed quadrangles and t two-cycles fixes f(f−1) ordered pairs and C(f,2)+t unordered pairs. Pair representatives are increasing full-plane point-mask pairs.

    sha256sum -c SHA256SUMS
    node replay.cjs
    node replay.cjs --all > regenerated.json
    cmp regenerated.json witness-orbits.json

No circuit-size search, new Lean verification, upstream submission or prize claim is made.
