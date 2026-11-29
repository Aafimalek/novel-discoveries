# One source and eight isolates require at least 41 larger omissions

Continue the [39-omission exclusion](thirty-nine-omissions.md) with the
same weak ground-minimal, height-six, one-source and eight-isolate
hypotheses. This is a written proof with a finite integer replay, not
a Lean result or the exclusion of the entire case. Let (d,a,b,c)
count omissions at ranks 3–6. Assume d+a+b+c ≤ 40.

## Chain failures and pair stars

Two missing sixes would require at least 40 holes by the earlier
incidence proof. Equality requires that they share a missing five,
that each has exactly five missing fives and ten missing fours, and
that they share five of the missing fours. Within either six, the
ten fours must supply twenty incidences into its five missing
fives; hence they are exactly their pairwise intersections. The
shared five contains only the four intersections involving it, a
contradiction. Thus c≤1.

If a present four A has no present five extension, its four absent
five extensions force all sixteen single-replacement fours missing.
These need 48 missing-triple incidences. The four triples of A have
degree four into the sixteen fours; all other triple degrees are at
most two. Equality in the budget and the incidence bound is required:
(d,a,b,c)=(20,16,4,0), with all four triples of A absent. The four
missing fives are precisely those extending A, so every other four
has a present five extension. A triple not contained in A has at
most two of its five four extensions in the single-replacement
pattern, so it has a present four different from A above it. Every
trace of rank at most two also extends to a triple not contained in
A. Thus these other negative-weight terms cancel in the old score.
Each of the four internal triple slices lies below the four-member
P chain A→6→7→8. If one of those exact B slices repeats, joining the
upper set in a comparable pair to a member of a different internal
slice gives a three-member B chain below that P chain. Thus at most
one internal slice can have a negative contribution, of at most 2L.
The four absent fives cost at most 8; the top supplies 8(L+1), giving
S≥6L>0.

If all fifteen fours above a pair U are missing, the proof for
budget 39 still forces the six triples above U to be missing and
at least one other missing triple per four, so d≥21. If b≥4,
equality would require d=21,a=15,b=4,c=0. The pure star has no
eligible missing five (each five contains at most three fours
above U), so b≤3 and c=0. The pair U itself is absent by closure.
Any exceptional triple not containing U needs at least four
extra fours; because distinct triples share at most one
four-extension, there can be at most one such exception. Every
lower trace other than U has a nonexceptional triple superset
(it has at least five triple supersets not containing U, and at
most one of these is exceptional).
The old repeat-slice proof on U and its six absent triples still
applies with b≤3 and gives a total cost at most 4L. The one
possible new exception costs at most 2L, and the missing fives
at most 6. Thus S≥8(L+1)−6L−6>0.

Away from these two configurations the earlier chain bounds, the
exception graph, and the ordinary repeat-score test apply unchanged.

## Exact residual checks

The first script uses the previous shadow and incidence search at
budget 40, and removes the full stars using the argument above.
It checks 40 projected groups, with 2,192 graph tests after the base
filters. It leaves 18 nonpositive scenarios on six four-masks,
each with t=3 exceptional triples, a=16,c=1,e=3 missing exceptions,
and (d,b) equal to (16,6), (17,6), or (16,7).
The second script verifies the following counts and deductions.

- For each mask there is only one eligible missing six, with exactly
  five eligible missing fives inside it. All five must be absent.
  When b=6, a present five extends the common union four of the three
  exceptional triples: only two of the forced five holes extend
  that four, plus at most one more. The exception graph is a clique,
  and the score is then strictly positive as before.
- When b=7, all eligible fives are missing. The sixteen largest
  triple degrees must be used (sum 48, with a strict gap at the
  cutoff), so the entire larger-hole family is fixed. There are 179
  present larger traces. The uniform score gives
  S≥8L−4−2Σ b_T for the three exceptional triples, before any
  further positive B contributions. As b_T≤L+1, L≥6 is impossible.
  At L=4 or 5 the sum must be at least 4L−2, forcing each slice to
  repeat. The remaining positive-rank B contribution has budget
  at most 10−2L, after subtracting the required L+1 top members.
  Thus there are exactly L+1 top members, no B members of ranks six
  or seven, and at most one rank-five B member for L=4 and none for L=5.
- For any candidate B trace Q of rank at most four, join a member
  with the upper set in each repeated exceptional slice whenever
  Q is not contained in the exceptional trace. This gives a
  three-member avoiding chain. A present P chain of length four
  above the join trace forbids it. So do unavailable ranks or too
  many distinct required five-slices. Sum the exact height-based
  slice caps over all other Q (or the trivial 2^L cap for an
  unconstrained slice). The replay gives |B|≤44 at L=4 and |B|≤59 at
  L=5. The weak inequality at the source requires |B|≥|P|≥179,
  so neither case is possible.

From this directory:

    node enumerate-forty.cjs > residual-forty.json
    node exclude-forty-residuals.cjs residual-forty.json

The first unresolved omission count is 41. The replay checks the
finite reductions only; no Lean verification is claimed.
