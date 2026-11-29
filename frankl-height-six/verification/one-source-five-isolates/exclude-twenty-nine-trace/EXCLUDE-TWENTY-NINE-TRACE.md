# The 29-trace profile is impossible

This is a written argument in the one-source, five-isolate case of a
weak ground-minimal no-strict-majority family of height at most six.
It uses the previous trace census and parity analysis; it has not
been formalized in Lean. Together with the written 30-trace
exclusion and the census, it excludes the one-source, exactly-five
case. It does not exclude multiple-source families, or settle height
six in general.

## Setting and the high-singleton slices

Let the five isolates consist of x,y and three other points H, called
the highs. Let P be the source-containing trace family, and B the
source-avoiding family, of size b. Write L for the number of leaves.
The two flags of a B-member record membership in x and y, in order.
In the 29-trace profile, P is the full isolate cube minus {x}, {y},
and {x,y}. The previous parity and repair argument gives

- equal doubled surpluses 2f_B(x)−b = 2f_B(y)−b = 1;
- doubled surplus at most −3 at each high and at most −29 at each leaf;
- L+1 distinct members of B with full isolate trace, from the
  source-avoiding maximum and its L co-leaf maxima.

There is a leaf (the unique source has an outgoing forcing edge), and
it occurs in all 29 source-containing members, so b ≥ 29 by the
ambient half bound. A B-trace must unite with every P-trace to a
P-trace. Since the empty trace belongs to P, the three missing
nonempty low-only traces cannot occur in B. Nor can a B-member have
empty trace: it could append a six-chain of source-containing sets
beginning at the empty trace, using the singleton of any high as its
next trace. Such extensions are strict at the junction because the
source-containing sets include the source and all leaves. Thus
every B-member contains some high.

For each a in H, let B_a be the family with high trace exactly {a}.
If j,k are the other highs, then inclusion–exclusion gives

    |B_a| = b−f_B(j)−f_B(k)+f_B(j,k) ≥ 3+f_B(j,k) ≥ L+4.

Here f_B(j,k) counts B-members containing both, and the last step uses
the L+1 full-isolate members. In B_a, the flag-00 slice has at most one
member, because a chain of five in P begins at the trace {a}. The flag
10 and 01 slices have height at most two, because chains of four in P
begin at {x,a} and {y,a}, respectively. These slices are union-closed
and have fixed isolate trace, so the only remaining coordinates are the
L leaves. In each nonempty height-two slice, distinct proper members
are incomparable and their union is the slice maximum. Their nonempty
complements in that maximum are therefore pairwise disjoint, and the
slice has at most L+1 members.

If B_a had no 11 member, at most one exclusive flag (10 or 01) could
occur by union closure. The preceding bounds would give |B_a| ≤ L+2,
contradicting |B_a| ≥ L+4. So every B_a has an 11 member. No 11 member
is join-irreducible in B, where join-irreducible means that it is not
the union of two proper B-members below it. Indeed, deleting such a
member preserves union closure, and decreases the doubled surplus of
both x and y from 1 to 0. The doubled surplus of every other point can
increase by at most 1 and remains nonpositive. Since b ≥ 29, this
would give a nonempty smaller-ground counterexample of the required
height. All irreducibility and decomposition statements are for the
actual family B, not the projected traces.

In any finite union-closed family, induction by strict inclusion
expresses every member as a nonempty union of join-irreducible members
below it: if not already irreducible, split it into its two proper
contributors and decompose each. For an 11 member of B_a, no constituent
is 11, so a constituent containing x has flag 10 and a constituent
containing y has flag 01. Their high trace must be {a}, because they
are subsets of the original member and no B-set has empty high trace.
Both exclusive slices of every B_a are therefore nonempty.

## Join bound for two height-two leaf families

Let F,K be nonempty union-closed families of height at most two on a
common universe S of L leaves. Let U be the union maximum of F and V
that of K; they need not be equal. For each proper A in F choose a point
in U minus A, and for each proper C in K choose a point in V minus C.
The omissions are pairwise disjoint on each side, as observed above.
The two sets of chosen points consequently have sizes |F|−1 and |K|−1.
They lie in U and V respectively, so at least
|F|+|K|−2−|U∪V| choices coincide across the two sides, when this lower
bound is positive.

A coincident choice determines an ordered pair of proper members A,C
and a nonempty intersection of their two omissions. Two distinct
coincident choices determine distinct ordered pairs: a member supplied
only one chosen point. For different ordered pairs, the corresponding
nonempty intersections are disjoint, since the omission sets are
disjoint on each side. Finally, putting W = U∩V, the exact identity is

    W minus (A∪C) = (U minus A) ∩ (V minus C).

Restricting to W is essential when the maxima differ. The right-hand
sides distinguish the resulting joins, and U∪V gives an extra join
whose omission on W is empty. Thus

    |{A∪C : A∈F, C∈K}| ≥ max(1, |F|+|K|−|U∪V|−1)
                         ≥ max(1, |F|+|K|−L−1).

This includes the case where either family consists only of its maximum.

## Global count

For i=1,2,3 let a_i,e_i,z_i count B-members with i highs and,
respectively, flag 00, either exclusive flag, and flag 11. Write
b_i=a_i+e_i+z_i. For each unordered high pair {a,c}, project the 10
slices of B_a and B_c to the leaves and apply the join bound. The
projection is bijective on a fixed trace, and the resulting unions
all have exactly high trace {a,c} and flag 10. Do the same for the 01
slices. Outputs from different pair/flag choices are disjoint, and
each high-singleton exclusive slice appears twice among the inputs.
It follows that

    e_2 ≥ 2 e_1 − 6L − 6.

Also e_3 ≥ 2 by unioning one nonempty member of a fixed exclusive
flag from each of the three high-singleton fibers, for both flags.
We have a_1≤3 from the 00 slice caps. Uniting 11 members from each
pair of different fibers gives z_2≥3 (distinct high pairs), and the
mandatory full-isolate sets give z_3≥L+1.

The sum of doubled surpluses of x and y is two, which says
Σ z_i = Σ a_i + 1. The total of the three high frequencies is at most
3(b−3)/2, giving b_1 ≥ b_2+3b_3+9. Substituting the first identity
into this inequality gives

    e_1 + 2a_1 ≥ 2z_2 + 4z_3 + 2a_3 + e_2 + 3e_3 + 8.

The bounds just proved imply e_1≥4L+18+e_2. Together with the join
bound this gives e_1≤2L−12, whereas e_2≥0 gives e_1≥4L+18.
These are incompatible for every nonnegative L.
