# Seven isolates require at least nineteen larger omissions

Assume the [one-source hypotheses](../README.md) for a weak ground-minimal
height-at-most-six Frankl counterexample with exactly seven isolates.
Its source-containing trace family omits at least **nineteen traces
of rank at least three**. This is a written proof supported by exact
finite checks.

Suppose there are at most eighteen omissions of rank at least three.
The [budget-eighteen reduction](eighteen-reductions.md) and
[exclusion of C2](eighteen-c2.md) leave a missing deep triple (T_0)
whose avoiding slice is tall and a missing four (J=I-T_0).
The C1 skeleton comprises the holes (T_0), its four four-extensions,
two side triples for each point in (J), (J), and three of the
four (J)-triples. The possible additional hole is a triple or a
nonpermitted four. All fives, all sixes, the full set (I), and
all twelve fours of type ((1,3)) with respect to (T_0,J) are present.
We use the notation (h(X)), chain cap (H) and height-two maxima (M_L)
of the [twelve-budget proof](twelve-omissions.md) and
[fourteen-budget proof](fourteen-omissions.md#height-two-slice-bounds).
Here (Lge5).

## The (J)-slice is short

The three-chain at (T_0) restricts every avoiding trace to be
contained in (T_0) or to have at least three points in (J).
Give each point in (T_0) weight (1), each point in (J) weight
(1/2), and each leaf weight (1/L). Put (c(X)=2w(X)-5).
The source score is (c(X)+1) and the avoiding score is
(c(X)+1-2mu/L). The source baseline over all 128 traces is 128.
Each rank-three or rank-four omission costs at most three, so the
source score before low omission terms is at least 74. The top and
co-leaf maxima contribute (6L+4). Avoiding members in the tall
(T_0)-slice and every allowed trace of rank at least five have
(c(X)ge1), giving nonnegative scores.

The empty trace and the three singletons of (T_0) lie below
present nondeep mixed triples. They have a combined cost at most
eight including low omission terms. At most two of the three
internal pairs are exceptional since three would require twelve
side-triple omissions. An exceptional pair has (c=-1), a present
four above it and an avoiding slice of height at most two.
Its cost is at most (M_L(0,2)le L/2+2), and its low omission
term is zero. Each nonexceptional pair has a present nondeep
triple above it and costs at most two after the low omission term.
The internal pairs therefore cost at most (L+6).
The short (J)-slice also has (c=-1), costing at most (L/2+2).

**A repeated (J)-triple empties its three present mixed fours.**
Suppose (X_1subsetneq X_2) are avoiding members of the same
(J)-triple (Q), and (Y) is an avoiding member of the four
(F=Q+{t}) for some (tin T_0). Their union (X_2cup Y)
is strictly above (X_2) and has trace (F). This gives a
three-member avoiding chain below the four-member source chain
from the present (F) through ranks five, six and seven.
It contradicts height six.

Each (J)-triple (Q) has a present mixed four above it, so its
avoiding slice has height at most two. Its score has (c=-2);
when it repeats its cost is at most (M_L(1,2)le9L/8+3).
Its three mixed fours are then empty. A nonrepeating slice has
at most one member by union closure, costing at most three.
Each of its three mixed fours has (c=0), so the combined four
cost is at most (3M_L(-1,2)le3L/8+3).
For any number of repetitions the four (J)-triples and
their twelve mixed fours therefore cost at most (9L/2+24).
The total margin is at least
[
  74+6L+4-igl(8+(L+6)+(L/2+2)+(9L/2+24)igr)=38>0.
]

## Both (T_0) and (J) are tall

The [budget-seventeen both-tall proof](seventeen-c1.md) supplies
its trace restrictions, coupling and rank-three slice bound with
the extra hole allowed. Its trace argument uses the presence of
all fives, sixes and the full set. Its coupling uses only the two
tall slices and the co-leaf maxima. Every singleton and the empty
trace still have present nondeep mixed triples above them, and
every internal pair still has a present four above it.
The proof bounds the costs of all three internal pairs using
at most two exceptional pairs, which remains true. A (J)-triple
still has a present mixed four above it.

Use the same adaptive weights (a) on (T_0), (3) on (J) and
(5/L) per leaf, with (7/3le ale17/3).
The additional source omission costs at most (11).
A missing fourth (J)-triple is the only change to the rank-three
slice costs. Bound this change conservatively by an extra
(max(0,M_L(3a-11,10))), while retaining the old charge
for the single present (J)-triple.
With (A=3a-11in[-4,6]) we have
[
  max(0,M_L(A,10))le |A|+10+Lmax_{0le xle1}x(A+10(1-x))
                  le16+32L/5.
]
The original margin is concave in (a) for a fixed leaf-coupling
configuration, and remains concave after subtracting the new
maximum. The exact endpoint replay with the added loss of 11 and
added slice cost gives a minimum of (785/3) for (5le Lle11).

For (Lge12), use the analytic tail estimate from the same
budget-seventeen proof. Its slope is at least (302/45),
its constant is at least (168), and its inverse-leaf term is
(-1620/L). Subtracting the new costs gives
[
  (14/45)L+141-1620/Lge146/15>0.
]
This excludes the both-tall case and completes the budget-eighteen
exclusion. The first unresolved omission budget for seven isolates
is nineteen.

Run `python3 -B replay-eighteen-c1.py` for the new trace obstructions,
short-slice arithmetic and independent rational replay of the adjusted
both-tall margins. The [receipt](eighteen-c1.log) pins that replay.
The [reduction replay](eighteen-reductions.log) and
[C2 replay](eighteen-c2.log) check the other case reductions. The
complete proof here is written, with earlier Lean results covering
some of its constituent chain and antichain facts.
