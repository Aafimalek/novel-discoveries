# Conditional singleton sieve for the fixed m=9 capacity duty

The 1679-row anonymous integer relaxation has an exact-checked
feasible profile. This note proves it cannot reconstruct real
signed magnitudes, and prepares 24 additional necessary rows.
Only fixed central orientation ID0 `------+++` and m=9 are involved;
the new relaxation has **not** been solved.

## Additive upper tail

Let A1>A2>A3>... be the 32 positive six-sign magnitudes.
As before A1=S6, the first-six weight total, and every A_i is
S6-2s where s is one of the first-six subset sums in [0,S6/2).
The two smallest nonempty subset scores are x1 and x2.
Hence A2=S6-2x1 and A3=S6-2x2. Every s using at least two
weights is at least x1+x2. Therefore every positive magnitude
from a subset of size >=2 is **at most**

    S6-2(x1+x2) = A2+A3-S6.

If the RHS is negative, there simply are no positive magnitudes
from such subsets; this does not affect the upper-tail argument.
In particular at most six noncentral magnitudes can exceed
A2+A3-S6, regardless of how many singleton scores lie below
S6/2. The central A1 is separately accounted for.

## A necessary implication on the capacity variables

The frozen closed anchor boxes bound S6>=433, and the largest
two upper endpoints of the eight noncentral anchors are 318
and 312. Fix a rational cutoff U in [312,335]. If no anonymous
magnitude can exceed U, then A2<=max(318,U) and
A3<=max(312,U). Put

    T=max(318,U)+max(312,U)-433.

Let F be the number of known noncentral anchors whose lower
endpoint strictly exceeds T. At most 6-F anonymous magnitudes
can exceed T. For outer capacity cells with binary masses n,
let L be the set of cells *entirely* strictly above T, and H
the set of cells containing any point strictly greater than U.
Cells in L have lower endpoint >T, or have lower endpoint T
with that endpoint excluded. Cells in H have upper endpoint
>U, whether or not it is reached. A sound sparse row is

    sum_{i in L} n_i - (23-(6-F))*sum_{j in H} n_j <= 6-F.

If some H mass is nonzero the inequality is automatic from the
total anonymous mass 23. Otherwise all 23 magnitudes are <=U,
and the argument above proves it. On a cell lying in both
sets its two coefficients are added. This implication is
stronger than demanding that the first four largest magnitudes
satisfy one subset addition: it limits the entire upper tail
to the six genuine singleton supports.

## Exact conflict and replay

For U=312 the threshold is T=197 and F=4. The 1679-row profile
has no occupied cell potentially above 312 and eight occupied
cells wholly above 197. Thus it needs eight anonymous singleton
magnitudes when at most two are possible. All 24 integer U
choices 312 through 335 reject this same profile.

    sha256sum -c SHA256SUMS
    python3 check.py

The source graph, previous integer model, and exact feasible
profile are pinned. The checker replays all previous integer
constraints and reconstructs the exact cut payload byte for byte.
No solver, Lean, or Git ran in this package. This rejects one
capacity vector, not the m=9 duty, floor, or whole orientation.
