# Six isolates: a multileaf star is excluded when there is a second source

Assume a weak ground-minimal height-at-most-six counterexample with
exactly six isolates and at least two forcing sources. Choose an
anchor leaf at a multileaf source and another at a different source.
The checked `cross_pair_top_subset_isolated_of_multileaf` lemma puts
the entire raw anchor fiber on the six isolates. The checked witness
count gives at least n+k−1 members of this fiber, for ground size n
and source count k. These two inputs do not assume unary stars.

For n≤12 the [12-element theorem](https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf)
excludes the configuration: adjoining the empty set converts at-least-half
in the enlarged family to strictly more than half of the original.
For n≥13 and k≥2 the fiber has at least 14 members. They have size
at least three. Indeed, if the ambient family contains a one- or
two-set A, in each exact outside-A slice union with A forces the
full trace. It offsets the possible empty trace, all middle traces
have zero score, and the empty-outside slice is strictly positive
because the ambient family is empty-free. Summing yields a strict
majority in A, contrary to the hypothesis.

Use Definition 23, Lemma 5, and Theorem 7 of [Marić, Vučković and Živković,
Fully Automatic, Verified Classification of all Frankl-Complete (FC(6))
Set Families](https://arxiv.org/pdf/1902.08765#page=29), an external
Isabelle/HOL-certified classification. Each componentwise dominance
of a sufficient profile on the six isolates forces Frankl completeness.
Relevant profiles (numbers of triples, quads, and quints) are
(0,5,6), (0,7,0), (1,6,5), (2,0,6), (3,0,4), (3,2,3),
(3,3,0), and (4,0,0). Avoiding all of them permits at most 13
members of ranks three through six, including at most one full
six-set. The arithmetic implication is checked in `fc_profiles_force`.
It applies to the fiber as a collection of actual sets, not just to
their projected traces.

An FC configuration contained in the ambient family gives a point
in at least half of the ambient family **after** adjoining the empty
set, since that enlarged family is still union-closed and contains
the same configuration. The point therefore occurs in strictly more
than half of the original ambient members, a contradiction.
For a unary design with one block covering all sources, the raw
fiber is likewise entirely on the six isolates, so the same
argument excludes that configuration.

This is a written reduction using an external classification.
The full result is not a Lean theorem and the one-source case
is not addressed.
