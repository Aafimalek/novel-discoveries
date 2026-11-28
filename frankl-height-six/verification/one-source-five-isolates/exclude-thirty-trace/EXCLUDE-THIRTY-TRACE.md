# The 30-trace profile is impossible

This is a written proof for the one-source, five-isolate branch of weak
ground-minimal Frankl counterexamples of height at most six. It uses the
previous explicit census and its notation. It has not been checked in
Lean. It does not exclude the 29-trace form or any multiple-source case.

Let I consist of the two marked isolates x,y and the three other
isolates H, called highs. Let P be the family of source-containing
traces, each of which determines a physical set because that set
contains the entire star. In the 30-trace profile,
P = 2^I minus { {x}, {x,y} }. Let B be the source-avoiding family,
b its size, and L the number of leaves. Write xy-flags such as 10
for membership of x and y, respectively.

Inherited facts are the following:
* B is union-closed, consists of nonempty sets, and has smaller ground.
  The ambient family has no seven-member strict chain. Any nonempty
  subfamily of B still satisfies those last two restrictions.
* The census parity/repair step gives the doubled surpluses
  2f_B(x)−b=2 and 2f_B(y)−b=0. Every other point has doubled surplus
  at most −2.
* There are at least L+1 distinct B-sets with full isolate trace:
  the B maximum and its L co-leaf maxima.
* The trace of a B-set is safe, namely its union with every trace
  in P belongs to P.

There is at least one leaf because the unique source has an outgoing
forcing edge. Each leaf occurs in all 30 source-containing sets; the
ambient half bound therefore implies b≥30. In particular deleting
two members from B leaves a nonempty family. The L≥7 input needed for
the earlier census is not needed again here.

## 1. Two distinct 10 subsets below any 11 member

Call a member join-irreducible if it is not a union of two proper
members below it. Deleting one such member preserves union closure:
a union of remaining members could equal the removed member only
if both contributors were proper subsets of it.

There is a 10 member because f_B(x)−f_B(y)=1; the difference is the
number of 10 members minus the number of 01 members. Every
inclusion-minimal 10 member is join-irreducible: if a union of two
proper subsets made it, some contributor would contain x, and
neither could contain y. Delete any join-irreducible 10 member D.
If B minus D had a join-irreducible 11 member A, delete A from it
as well. The resulting family is union-closed, nonempty, smaller
in ground than the ambient family, and cannot contain a seven-chain.
Deleting D and A decreases the total by 2, the x-frequency by 2,
and the y-frequency by 1. The two new doubled surpluses are both 0.
Every other doubled surplus rises by at most 2, so is at most 0.
That is a smaller-ground counterexample, impossible.

It follows that B minus D has no join-irreducible 11 member. In any
finite union-closed family every member is a finite nonempty union of
join-irreducibles below it: prove this by induction in the strict
inclusion order, splitting each reducible set into its two proper
contributors. Since every 11 member A of B survives the deletion of
D, this induction for B minus D supplies some constituent containing
x; it must have flag 10, since 11 is not a join-irreducible there.
Thus A has at least one 10 subset. If it had exactly one such subset
D_A in B, this D_A would itself be inclusion-minimal with flag 10
(a smaller 10 subset would be a second one below A), hence
join-irreducible. Apply the conclusion with D=D_A for a contradiction.

Therefore every 11 member lies above two distinct 10 members.
These give a strict two-chain of 10 members below it: use the
members themselves if comparable, or one member and their (strictly
larger) union otherwise. Appending the 11 member gives a three-chain.

## 2. Uniform upper bounds in a one-high fiber

A B-chain all of whose isolate traces are contained in the bottom
trace of a source-containing chain can append that chain. This is
because each containing set includes all leaves, and the source makes
the junction strict. The empty trace is therefore impossible for B:
a six-chain in P starts at the empty trace, with its next member the
singleton of any high. Trace {y} supports at most one B member, since
a five-chain starts at {y} (add a high next). The missing traces {x}
and {x,y} are unsafe because the empty trace belongs to P. Thus
the number epsilon of B members containing no high is either zero
or one.

Fix a high a and let B_a contain the members whose high trace is
exactly {a}. Even the subfamily with high trace contained in {a}
has height at most three, by appending a three-chain starting at
{x,y,a}. The 00 slice in B_a has at most one member because a five-chain
starts at {a}. The 10 and 01 slices each have height at most two,
by the four-chains starting at {x,a} and {y,a}; their fixed traces
leave only the L leaf coordinates.

The 11 slice in B_a has at most one member. If two were comparable,
the larger would extend the three-chain established beneath the
smaller. If incomparable, the union in this same slice would do so.
Either would be a four-chain in a family of height at most three.

A nonempty height-two union-closed slice has a union maximum. Any
two distinct proper members are incomparable and their union must
be that maximum. Hence the nonempty complements of the proper
members inside that maximum are pairwise disjoint. This bounds each
exclusive-flag slice by L+1.

When both exclusive slices are nonempty, they share one leaf budget.
Let X and Y be the respective 10 and 01 maxima, and W the unique
11 member. Every union of a 10 and a 01 member is precisely W,
including X union Y. For any 10 member C, a leaf in X minus C lies
in Y, since C union Y is also W. Likewise omissions from Y of a 01
member must lie in X. If a leaf occurred in an omission on both
sides, the two omitting members' union would miss it, contrary to
that union being W. Thus all the nonempty omission sets of the
proper members from both slices are pairwise disjoint on the same
L leaves. The two slices together have at most L+2 members.
Adding the at-most-one 00 and 11 members gives |B_a|≤L+4.
If either exclusive slice is empty, the bound improves to L+3.
If the 11 slice is empty, both exclusive slices cannot coexist
by union closure, and the bound improves to L+2.

## 3. Bootstrapping the lower counts

Let j,k be the other two highs. The number of B members containing
neither j nor k is |B_a|+epsilon. Inclusion–exclusion and the
doubled deficits of j,k give

    |B_a| + epsilon = b−f_B(j)−f_B(k)+f_B(j,k) ≥ 2+f_B(j,k).

Here f_B(j,k) is the number containing both highs. The L+1 full
isolate traces give |B_a|+epsilon≥L+3, so each B_a is nonempty.
Unite an arbitrary member of B_j with one of B_k. Their union has
exact high trace {j,k}, distinct from all L+1 compulsory full-high
members. Hence |B_a|≥L+4−epsilon≥L+3. By the preceding no-11 cap,
each B_a has its unique 11 member. A 10 subset of this member cannot
have high trace empty, since the trace {x} is unsafe, so it belongs
to B_a. Now unite equal flags across B_j and B_k for flags 10 and
11. These give two distinct high-pair members, improving the lower
bound to |B_a|≥L+5−epsilon≥L+4. Therefore neither exclusive slice
can be empty, by the L+3 bound. Uniting their 01 members across the
two fibers gives a third distinct high-pair member. The final bound
is |B_a|≥L+6−epsilon≥L+5, contradicting |B_a|≤L+4.
