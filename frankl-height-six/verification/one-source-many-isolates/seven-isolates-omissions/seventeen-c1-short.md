# Budget seventeen, configuration C1: at least one short slice

Under the [one-source setup](../README.md), a weak ground-minimal
height-at-most-six Frankl counterexample with exactly seven isolates
cannot have configuration C1 with either of its two potentially tall
slices of height at most two. Together with the [both-tall exclusion](seventeen-c1.md),
this excludes C1 at budget seventeen. This is a written proof with
an exact finite replay. The other budget-seventeen configurations
remain separate.

Write \(I=T_0\sqcup J\), with \(|T_0|=3\), \(|J|=4\), and \(L\ge5\) leaves.
The missing traces of rank at least three are \(T_0\), its four
four-extensions, two of the three side triples for each \(j\in J\),
the four \(J\), and three of the four triples inside \(J\). Thus exactly
twelve triples and five fours are missing. All ranks five through
seven and every other rank-three or rank-four trace are present.
Let \(P\) be the source-containing trace family and \(B_T\) the exact
source-avoiding slice. Let \(h(T)\) be the maximum length of a
\(P\)-chain containing \(T\) in every member.

Every singleton and the empty trace lie inside a present mixed
triple with one point of \(T_0\) and two of \(J\). Every pair not
inside \(T_0\) has such a triple too. A pair inside \(T_0\) is
exceptional only if its four side triples are all missing, so at
most two pairs are exceptional. Every exceptional pair lies in a
present four having two points from each part. Every present
triple and every missing triple other than \(T_0\) extends to a
present four. All these fours extend upward through the forced
ranks. The same chains gain one member if their lower trace is
itself present.

## The deep-triple slice has height at most two

Apply (A) from the [budget-sixteen proof](sixteen-omissions.md#the-antichain-bound).
Its low-slice caps still apply by the preceding chains and the
assumption on \(B_{T_0}\). Each avoiding member of rank at least four
contributes a nonnegative avoiding term to \(\Psi\), even when
\(B_J\) has height three. So its contribution costs at most the
corresponding omission term, as in (A).

Let \(r\) count repeated exceptional pairs, and \(t\) repeated
missing triples. Each repeated pair makes its four side slices
empty. A comparable pair in that avoiding slice joined with a
member in one of its side slices would give a three-member
avoiding chain below at least four source-containing members.
The four forbidden side triples of one pair are distinct from
those of any other exceptional pair, since every side triple
specifies its two \(T_0\)-points. Therefore \(t\le12-4r\). Formula (A)
with \(d=12\), \(a=5\), \(f=0\) and \(E\le2\) yields
\[
 \Psi\ge 32+4L-5-\tfrac35\cdot12-2-\tfrac{(12-4r)L}{4}-rL
      =\tfrac{89}{5}+L>0.
\]
This contradicts the weighted frequency inequality \(\Psi\le0\).

## The deep-triple slice is tall and the J slice is short

A three-chain in \(B_{T_0}\) forces every avoiding trace to lie in
\(T_0\) or meet \(J\) in at least three points. Otherwise joining
its upper member with the violating trace gives a four-member
avoiding chain at a trace contained in a five, a six and \(I\)
in \(P\). This is the one-sided version of (S1) in the both-tall
proof.

Give each point of \(T_0\) weight 5, each point of \(J\) weight 3,
and each leaf weight \(3/L\). For an avoiding member of trace
\(T\) missing \(\mu\) leaves, the score from the weighted
frequency inequalities is
\[
 c(T)+3-6\mu/L,\qquad c(T)=2(5|T\cap T_0|+3|T\cap J|)-27.
\]
The source-containing contribution is \(384\) minus the sum of
\(c(T)+3\) over missing traces. The rank-three and rank-four holes
have scores \(6\) on \(T_0\), \(12\) on each of its four extensions,
\(2\) on each of the eight side triples, \(0\) on \(J\), and
\(-6\) on each of the three missing \(J\)-triples. This subtracts
\(52\), giving \(332\) before the terms for any missing traces of
rank at most two. Those latter omission terms are nonnegative.

For a height-at-most-two slice use \(M_L(A,B)\) as in the
[budget-fourteen proof](fourteen-omissions.md#height-two-slice-bounds),
upper-bounding the cost \(A+B\mu/L\). In this application \(B=6\).
If the maximum has \(k\) leaves, optimizing over slice size uses
either one member or \(k+1\) members. The first bound is \(A+6\).
The second is \(A+6+Lx(A+6(1-x))\) with \(x=k/L\). Hence for the
four values used here,
\[
 M_L(A,6)\le A+6+Lg_A,\quad
 g_A=\max_{0\le x\le1}x(A+6(1-x)),\quad
 (g_4,g_6,g_0,g_{-4})=(25/6,6,3/2,1/6).
\]

The only costs that need subtracting from the source estimate
and the top contribution are as follows. In the first two rows,
include the omission term for any missing trace of rank at most two.

| Avoiding traces | Total cost bound |
|---|---:|
| Empty trace and three singletons of \(T_0\) | \(24\) |
| Three pairs of \(T_0\), at most two exceptional | \(2(25L/6+10)+6\) |
| Three missing \(J\)-triples | \(3(6L+12)\) |
| Present \(J\)-triple | \(12\) |
| The short \(J\)-slice | \(3L/2+6\) |
| Twelve fours with one point of \(T_0\) and three of \(J\) | \(12(L/6+2)\) |

For a nonexceptional low trace, presence gives height zero for its
avoiding slice, and absence gives at most one member. The omitted
source member and the possible avoiding member together cost at
most \(6\). An exceptional pair has \(c=-7\). If present it has
at most one avoiding member, costing at most \(10\). If absent
it has height at most two, hence the cost is at most \(M_L(4,6)\),
even dropping the favorable low-rank omission term. The other
rows follow from \(c=-9,-3,1\) respectively on \(J\)-triples,
\(J\), and the mixed fours. The present \(J\)-triple alone has
an at-most-one-member slice. The deep-triple slice and all
allowed traces of rank at least five have \(c(T)\ge3\), so
each of their avoiding members scores at least zero.

The full trace contributes at least \(30(L+1)-6=30L+24\) from
the avoiding top and all co-leaf maxima. The cost table sums
to \(179L/6+128\). The total weighted score is therefore at least
\[
 332+(30L+24)-(179L/6+128)=L/6+228>0,
\]
again contradicting the weighted frequency inequality.

## Replay

From this directory run `python3 replay-seventeen-c1-short.py`.
It reconstructs all 324 labelled C1 rank-three/rank-four patterns,
checks union closure and the required chain lengths, and verifies
the two rational margins. The replay covers the exact trace facts
and arithmetic. The [replay record](seventeen-c1-short-replay.txt) pins the source and output.
The structural reductions using union closure
and the frequency inequalities are the written arguments above.
