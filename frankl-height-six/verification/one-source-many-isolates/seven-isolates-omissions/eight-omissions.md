# Seven isolates require at least nine larger omissions

**Claim (written proof + exhaustive finite check).** In the
[one-source setup](../README.md), a weak ground-minimal counterexample of
height at most six with exactly seven isolates and one forcing source omits
at least **nine** traces of rank at least three from (P). This extends
[the budget-seven exclusion](seven-omissions.md); the first unexcluded budget is now nine.

Notation is as in `seven-omissions.md`: leaf count (L≥5), score
(S=\sum_T(b_T-1_{T\notin P})(2|T|-7)\le 0), (a) omitted fours, (d) omitted
triples, (t) omitted triples whose avoiding slice repeats ("repeat triples").
Budget eight means (a+d\le 8).

## Reductions that carry over unchanged

Every argument of `seven-omissions.md` that bounds a count by "at least nine
omissions" still applies at budget eight. So (a\le2), all fives are present, at most one exceptional pair (U) exists, and
there are no nonextending singletons or empty traces. The bound (s-5r\le15) does not
depend on the budget. Hence, without an exceptional pair,

[ S \ge (7-t)L - a - 8 + 3r_5 + u_4, ]

where (r_5) counts distinct rank-five unions of repeat triples meeting in one
point (present fives in (B), weight 3), and (u_4) counts omitted fours
realised as unions of two repeat triples (each cancels that four's (-1)).
Two repeat triples meeting in two points must have an *omitted* four as union
(the comparable-pair join argument). This is constraint (J). Every omitted four contains at least three
omitted triples. This is constraint (M).

## No exceptional pair

* (t\le4): (S\ge 3L-10>0).
* (t=5): if (a\le1), (S\ge2L-9>0). If (a=2), then (d\le6) and the finite check
  gives (3r_5+u_4\ge 8).
* (t=6): if (a\le1), the two-rank-five-union argument of `seven-omissions.md`
  applies verbatim (it uses only (a\le1)), giving (S\ge L-3>0). If (a=2), then (d=6), and
  the check gives (3r_5+u_4\ge14), so (S\ge L+4>0).
* (t=7): if (a=0), the packing argument of `seven-omissions.md` applies.
  If (a=1), then (d=7) and the check gives (3r_5+u_4\ge 37>9).
* (t=8): forces (a=0), so the eight repeat triples pairwise meet in at most one point.
  Such a family covers 24 distinct point pairs of a 7-set, which has only 21. The check
  confirms that no such family exists.

## A unique exceptional pair (U)

The five star triples (U+i) are omitted. Let (o) be the number of omitted triples
outside the star, so (a+o\le3). Each omitted four needs a missing triple
outside the star.

* *(U)-slice repeats.* No star triple has an avoiding slice. The cost is at most
  (3L+oL), so (S\ge(4-o)L-a-8). This is positive unless (o=3,a=0). In that case the three
  outside repeat triples satisfy (J) with no omitted four. The check gives
  (3r_5\ge6), so (S\ge L-2>0).
* *(U)-slice does not repeat.* Distinct star triples meet in (U), so by (J)
  the repeated star triples (R) satisfy (\binom{|R|}2\le a). The cost is at
  most (3+|R|L+oL). The cases are (a=0): (|R|\le1,o\le3), giving (S\ge3L-11>0); (a=1):
  (|R|\le2,o\le2), giving (S\ge3L-12>0); and (a=2): (|R|\le2,o\le1), giving (S\ge4L-13>0).

Every case gives (S>0), which contradicts weakness. ∎

## Replay

```sh
python3 replay-eight-budget.py
```

It runs in about one second with exact integers. It enumerates omitted fours up to (S_7)
and repeat-triple families by backtracking under (J), then checks (M) for the
omitted fours and the minimum gains above. The output is in `eight-budget.log`.
The reductions themselves are written (not Lean-verified). They reuse the
Lean-checked comparable-slice and join lemmas of `FranklComparableSliceJoin.lean`
in the same way as the budget-seven proof.
