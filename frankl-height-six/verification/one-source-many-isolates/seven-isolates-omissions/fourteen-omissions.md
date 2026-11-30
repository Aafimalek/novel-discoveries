# Seven isolates require at least fifteen larger omissions

**Claim (written proof + two independent exact finite replays; not Lean).**
In the [one-source setup](../README.md), a weak ground-minimal counterexample
of height at most six with exactly seven isolates and one forcing source omits
at least **15** traces of rank at least three from \(P\). The first
unexcluded budget is fifteen.

This extends [twelve-omissions.md](twelve-omissions.md), whose notation,
chain bound (H), leaf-weighted inequality (★) and per-trace bounds are used
verbatim. Assume \(m=d+a+f\le14\).

## Height-two slice bounds

For a slice of height at most two whose maximum has \(k\) leaves and which
has \(b\ge1\) members, \(b\le k+1\) and \(\sum\mu\le b(L-k)+k\). Hence for
\(A\in\mathbb R,B\ge0\),
\[
 \sum_{X}\Bigl(A+\frac{B\mu(X)}L\Bigr)\le
 \max_{0\le k\le L,\ 1\le b\le k+1}\Bigl(Ab+\frac BL\bigl(b(L-k)+k\bigr)\Bigr)=:M_L(A,B).
\]
The expression is linear in \(b\) with slope \(A+B(L-k)/L\). If the slope is
nonnegative take \(b=k+1\), giving \((k+1)A+B(k+1-k^2/L)\); otherwise take
\(b=1\), giving \(A+B\). Maximizing over real \(k\in[0,L]\):
\(M_L(0,1)\le L/4+1\) (at \(k=L/2\)), \(M_L(1,1)\le L+2\) and
\(M_L(3,2)\le3L+5\) (increasing, \(k=L\)), \(M_L(1,2)\le 9L/8+3\)
(\(k=3L/4\)), and \(M_L(-1,2)\le\max(L/8+1,\,1)\) (\(k=L/4\), or \(b=1\)
when \(k>L/2\)). The replays evaluate \(M_L\) exactly on the integer grid and
by brute force over all union-closed height-two families for \(L\le4\).

## Closure facts at budget at most fourteen

All are exact minima over union-closed \(P\) (lower traces free), replayed by
both programs.

1. A missing five costs at least 11 omissions, two cost at least 17. So
   \(f\le1\), and \(f=1\) forces \(a\ge4,d\ge6\). Every present four lies in a
   present five.
2. A **deep** triple is one whose four four-extensions are all missing. A
   missing deep triple costs at least 13, a present one at least 16, two deep
   triples at least 19 (the independent replay certifies at least 18), and a deep triple together with any further missing
   four or five at least 15. So there is at most one deep triple \(T_0\); it
   is missing; then \(a=4\), \(f=0\), the missing fours are \(T_0\cup\{x\}\),
   and for each \(x\notin T_0\) at least two of the three *side* triples
   \((T_0\setminus\{t\})\cup\{x\}\) are missing, so \(d\in\{9,10\}\).
3. Every nondeep triple lies in a present four, hence (fact 1) in a present
   four–five–six–\(I\) chain: \(h\ge4\), and \(h\ge5\) if present. A deep
   \(T_0\) has \(h(T_0)=3\).
4. A singleton or the empty trace lies in a present triple (fifteen
   candidates, at most fourteen missing), so \(h\ge5\), or \(\ge6\) if present.
   A pair lies in a present triple (then \(h\ge5+[\,\cdot\in P]\)) or is
   *exceptional*; an exceptional pair lies in a nondeep triple, so
   \(h\ge4+[\,\cdot\in P]\).
5. Let \(E_{\max}(d)\) be the largest number of exceptional pairs possible with
   \(d\) missing triples (pairs whose five triples are all among them). By
   brute force over all \(2^{21}\) graphs on seven points,
   \(E_{\max}(d)=0,0,0,0,0,1,1,1,1,2,2,2,3,3,4\) for \(d=0,\dots,14\).

## No deep triple

Everything in [twelve-omissions.md](twelve-omissions.md) goes through with
\(d\le m-a-f\le14-a-f\) and the exact bound \(E\le E_{\max}(d)\):
\[
 \Psi\ \ge\ 3+4L-a-2f+n-(d-n)\frac L4-E_o-rL ,\qquad n\ge5r .
\]
The replays check this is positive for every admissible integer tuple and
\(L\ge5\). The tight case is \(m=14\), \(a=f=r=0\), \(d=14\), \(E=4\):
\(\Psi\ge-1+L/2\ge3/2\).

## A deep triple whose slice has height at most two

Then \(T_0\) obeys the bound for a missing triple and the twelve-omission
accounting applies, with one change: \(h(T_0)=3\), so a repeated exceptional
pair inside \(T_0\) only empties the slices of its four triples other than
\(T_0\), and two repeated exceptional pairs may meet when their union is
\(T_0\). The excluded triples of different repeated pairs are still distinct,
so \(n\ge4r\). With \(a=4\), \(f=0\), \(d\le10\), \(E\le E_{\max}(10)=2\):
\[
 \Psi\ge-1+\frac{3L}2+n\Bigl(1+\frac L4\Bigr)-E_o-rL\ge-1+\frac{3L}2+4r-E_o>0 .
\]

## A deep triple whose slice has height three

Write \(T_0=\{1,2,3\}\), \(J=I\setminus T_0\). Let \(X_1\subsetneq X_2\subsetneq X_3\)
lie in \(B_{T_0}\). If \(Z\in B\) has a trace \(T'\not\subseteq T_0\), then
\(X_1\subsetneq X_2\subsetneq X_3\subsetneq X_3\cup Z\) ends at \(T_0\cup T'\).
If that union has rank four it is a missing four \(T_0\cup\{x\}\), below a
present five, six and \(I\); if rank five it is a present five, below a six and
\(I\). Either way there is a seven-chain. So **every \(B\)-trace is contained in
\(T_0\) or contains at least three points of \(J\).**

Now weight the isolates of \(T_0\) by \(2\), those of \(J\) by \(1\), and the
leaves by \(1/L\). Summing these frequency inequalities,
\(\sum_X c(X)\le0\) with \(c(X)=2\alpha(T)-9-2\mu(X)/L\), \(T=X\cap I\),
\(\alpha(T)=2|T\cap T_0|+|T\cap J|\), and \(\sum_{T}(2\alpha(T)-9)=128\).

* \(P\)-side: \(128-\sum_{T\notin P}c(T)\). Missing: \(T_0\) (\(c=3\)), the four
  fours (\(c=5\)), the side triples (\(c=1\)), at \(m=14\) one more triple
  (\(c\le1\)); missing lower traces have \(c<0\) and only help. So at least
  \(128-3-20-9=96\).
* \(I\): \(c=11\), so \(U\setminus\{s\}\) and the \(C_\ell\) give \(11L+9\).
* \(B_{T_0}\), fives and sixes with at least three \(J\)-points: \(c\ge3\), so
  every member is \(\ge1\).
* Pairs inside \(T_0\) (\(c=-1\)): nonexceptional ones are \(0\) if present
  (\(h\ge6\)) and \(\ge1-3=-2\) if missing; an exceptional one is \(\ge-3\) if
  present and \(\ge1-M_L(1,2)\ge-9L/8-2\) if missing. At most two pairs of
  \(T_0\) are exceptional (three would need all twelve side triples).
* Singletons of \(T_0\) (\(c=-5\)) and the empty trace (\(c=-9\)): \(\ge-2\).
* \(J\)-triples (\(c=-3\)): present ones \(\ge-5\); a missing one (possible only
  as the extra omission at \(m=14\)) has \(h=4\) and is
  \(\ge3-M_L(3,2)\ge-3L-2\).
* \(J\) itself (\(c=-1\), present, \(h=4\)): \(\ge-M_L(1,2)\ge-9L/8-3\).
* The twelve fours with three \(J\)-points (\(c=1\), \(h=4\)):
  \(\ge-M_L(-1,2)\ge-L/8-1\) each.
* No other trace occurs in \(B\).

The worst total is at least \(56+\tfrac{49}8L\) (and \(63+\tfrac{25}8L\) when
the extra omission is a \(J\)-triple), which is positive. This contradicts the
weighted inequality. ∎

## What happens at fifteen

At \(m=15\) all fifteen triples through one isolate may be missing. Then
\(E=6\) and that singleton has \(h=4\), so the crude bound
\(3+L/4-E\) is negative at \(L=5\). Such configurations need the finer
join restrictions (two repeated triples meeting in two points need a missing
union four, and a repeated trace empties many slices); they are not handled
here.

## Replay

```sh
python replay-fourteen-budget.py
node replay-fourteen-budget-independent.mjs
```

Logs: `fourteen-budget.log`.

## Lean (kernel-checked pieces)

[`FranklLeafWeightedScore.lean`](../../../lean/FranklLeafWeightedScore.lean)
(log `logs/FranklLeafWeightedScore.log`, clean `-DwarningAsError=true` build,
audits `propext`, `Classical.choice`, `Quot.sound`) checks:

* the leaf-weighted inequality (★) from the frequency hypotheses;
* the height-two slice structure \(|G|\le|W|+1\),
  \(\sum\mu\le|G|(L-|W|)+|W|\);
* the five closed-form slice maxima;
* the final inequalities of the twelve- and fourteen-omission notes.

The closure minima, \(E_{\max}\) and the per-trace assembly are still written
and computed.
