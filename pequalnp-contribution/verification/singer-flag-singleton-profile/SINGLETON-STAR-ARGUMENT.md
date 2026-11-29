# Singer flag singleton profiles: an exact reduction for L-meta-17744
This helper is math + small finite Python, not a Lean theorem or a solution
to the 56-gate target. The desk lease remains released; nothing is sent.

Use the canonical flag (point 0, line 0) of the order-three Singer plane,
as allowed by the existing Lean normalization. Let V be the 24 remaining
point and line variables. A line l contains {0,1,3,9}+l modulo 13.
For each quadrangle Q, erase the flag point from its points and the flag
line from its missing lines. Write H_Q for this 24-variable support.
A monotone function's hit family is {Q : f(H_Q)=1}, as in the posted gap.
Let A_f be its accepted remaining singletons {v ∈ V : f({v})=1}.

**Exact finite geometry lemma.** Each v∈V belongs to at least one H_Q.
Distinct u,v∈V fail to coexist in any H_Q if and only if they form a
remaining incident point–line pair. In particular every pair of the
same variable type has a quadrangle witness. To verify: enumerate
the 715 four-point sets, retain the 234 for which each line meets at
most two points, and build missing lines by literal intersection.
Against their 234 reduced supports, the 276 distinct active pairs
split by number of witnessing supports as 45 with zero, 66 with nine,
66 with 18, and 99 with 24. Independently generate all 45 remaining
incidences and verify equality with the zero-witness pairs, not just
matching cardinalities. The machine-readable output cites a specific
quadrangle for each of the 231 positive pairs and all 24 singletons.
Any incidence pair is excluded from a support by its very definition.
The counts code runs with only ordinary Python and does not search circuits.

**Consequence for two outputs.** If f,g are monotone and their accepted
quadrangle families are disjoint, then A_f and A_g are disjoint. Moreover
every pair in A_f×A_g is an incidence: if u and v could coexist in H_Q,
monotonicity would make both outputs accept Q. This uses no restriction
on circuit size or DAG sharing. If both singleton sets are nonempty,
they have opposite types: fix v∈A_g and every u∈A_f has the opposite
type, and then fix u∈A_f. The projective plane has no incidence K₂,₂
(two distinct lines meet at exactly one point, checked directly for
Singer lines), so at least one singleton set is a singleton. All vertices
of the other set belong to its at-most-four neighbors. In this branch,
at least 19 of the 24 active singleton inputs are rejected by both
outputs. Removing the flagged point/line is crucial: the claim is
about the active variables, not the unused two inputs.

**Sharpness as a profile criterion, not as a size result.** For any
nonempty A,B contained in V such that every cross pair is an incidence,
take f(X) = [X contains an incidence] ∨ [X intersects A], and take g
analogously with B. These are monotone, accept every positive incidence,
and have exactly the designated singleton profiles. Each singleton has
some supporting Q, so the corresponding hit families are nonempty.
A quadrangle support contains no incidence and cannot intersect both
profiles, proving disjointness. Thus when both outputs accept at least
one active singleton, these incidence stars describe precisely the
possible profiles if there is no gate budget. This does not classify the
one-empty or both-empty cases and does not prove a 56-gate lower bound.

For a later formal reduction, prove the generic implication by
monotonicity and replay the 231 finite witnesses by small ordinary
Lean checks; the no-K₂,₂ condition can be checked by the one common
point calculation. In a search with explicit sample values, either
branch on an empty profile or enforce the incidence-star condition.
This is distinct from the shared-output AND/meet construction, the
canonical flag symmetries, and the existing one-NOT helpers (which
concern a different circuit target). No novelty or upstream acceptance
is claimed.

Replay: python3 check.py; sha256sum --check --status SHA256SUMS.
