# C2 is excluded with one further omission

Assume the [one-source hypotheses](../README.md) for a weak ground-minimal
height-at-most-six Frankl counterexample with exactly seven isolates.
The [budget-eighteen reduction](eighteen-reductions.md) leaves a tall
missing deep-triple slice and a C1 or C2 missing four (R), with at
most one further triple or four hole. Here the C2 option is excluded.
This is a written proof supported by exact trace and score checks.

Write (I=T_0sqcup J), (T_0={t,t_1,t_2}),
and (R={t}cup Q) for a triple (Qsubset J). Let (j_0) be the
point of (Jsetminus Q). The budget-seventeen C2 omissions are
(T_0), its four four-extensions, two side triples over each point of
(J), (R), and three triples inside (R). All ranks five through
seven and all permitted fours except (R) are present. Here a
permitted four is (J) or a four containing three points of (J).
The extra hole, when it exists, is a triple or a nonpermitted four.

Every internal pair has a present four-extension, and at most two
internal pairs are exceptional. Three would need all twelve side
triples absent, while at most nine can be absent. The empty trace and
each singleton of (T_0) have a present mixed triple with one
(T_0)-point and two (J)-points above them. Such a triple is
nondeep, so these low traces have (hge5), with (hge6) when
they are present. Both (Q) and the other (J)-triples have (hge4)
through the present four (J), and have (hge5) when present.

## If the (R)-slice is tall

The two three-chains at (T_0) and (R) require an avoiding trace
(X) to be contained in each tall trace (T) or to have
(|Xcup T|ge6). Otherwise the join with the chain top gives a
four-member avoiding chain below the present five, six and full
source trace. The allowed traces of rank at most four are exactly
the empty trace, ({t}), ({t_1,t_2}), (T_0), (Q), (R),
and the six fours ({j_0,q,q',t_i}) with
({q,q'}subset Q) and (iin{1,2}). Those six fours are present.

Use the [budget-seventeen both-tall weights](seventeen-c2.md)
(w_t=1), (w_{t_1}=w_{t_2}=3/2), (w_q=1) for (qin Q),
(w_{j_0}=0), and weight (1/L) on each leaf. The source score
of a trace is (c(X)+1), where (c(X)=2w(X)-7). The avoiding score
is (c(X)+1-2mu/L), with (mu) counting missing leaves.
The total score over all 128 source traces before omissions is 128.
Each rank-three or rank-four omission costs at most four. Hence the
source baseline before low omissions is at least (128-18cdot4=56).
The top and co-leaf maxima contribute (8L+6).
Both tall slices and all allowed high traces have (cge1), so
their avoiding scores are nonnegative.

The empty trace and ({t}) each cost at most two after the low
omission term. The pair ({t_1,t_2}) and the triple (Q) each
have (c=-1) and height at most two in their avoiding slices.
Each costs at most (M_L(0,2)le L/2+2), and the low omission
term for the pair is zero. Each of the six permitted mixed fours
has (c=0) and costs at most (M_L(-1,2)le L/8+1).
All other low omission terms are nonnegative, since no rank-at-most-two
trace has (c+1>0). Thus the total score is at least
[
  56+8L+6-igl(4+2(L/2+2)+6(L/8+1)igr)=48+25L/4>0.
]

## If the (R)-slice is short

The tall slice at (T_0) alone requires each avoiding trace to be
contained in (T_0) or to have at least three (J)-points. Use the
[budget-seventeen short-slice weights](seventeen-c2-short.md)
(5,3,3/L) on (T_0,J,Lambda). The earlier C2 source baseline
was 316 before low omissions. The extra hole costs at most eight,
the maximum source score of a triple or a nonpermitted four outside
the mandatory deep fours. Hence the new baseline is at least 308.

Only two of the four (J)-triples can be missing, and each missing
one still has a present four-extension at (J). The old short-slice
proof bounds a missing (J)-triple by (6L+12) and a present one
by 12. Now the total for that row is at most (12L+48).
Every other row retains its cap. The empty trace and three internal
singletons cost at most 24. The internal pairs cost at most
(25L/3+26) because at most two are exceptional. The short (J)
slice costs at most (3L/2+6). The twelve permitted mixed fours
cost at most (2L+24); all but (R) are present and (R) is short.
All permitted higher avoiding slices and the (T_0)-slice have
nonnegative scores. With top contribution (30L+24) the margin is
[
  308+30L+24-(143L/6+128)=204+37L/6>0.
]
Both cases contradict the weak frequency inequalities.

The exact replay independently enumerates the allowed traces and
checks 13,608 labeled relaxations of the C2 skeleton, allowing an
extra triple or nonpermitted four without requiring union closure.
This checks the slice-support facts on a superset of the relevant
patterns. Run `python3 -B replay-eighteen-c2.py`.
[Replay receipt](eighteen-c2.log).

The remaining class after this reduction has (R=J), with a tall
(T_0)-slice, all fives present, and one extra triple or four
omission beyond the C1 skeleton. The budget-seventeen exclusions
cover the C1 skeleton with no extra omission. The
[budget-eighteen proof](eighteen-omissions.md) closes the extension.
