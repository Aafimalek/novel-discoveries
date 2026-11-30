# Seven isolates require at least seventeen larger omissions

**Claim (written proof + two independent exact finite replays; not Lean).**
In the [one-source setup](../README.md), a weak ground-minimal counterexample
of height at most six with exactly seven isolates and one forcing source omits
at least **17** traces of rank at least three from \(P\). The first unexcluded
budget is seventeen.

This sharpens [fourteen-omissions.md](fourteen-omissions.md) by one more
observation, an **antichain bound** for the low avoiding traces, and treats the
three configurations that first appear at budgets fifteen and sixteen. All
notation, the chain bound (H), the inequality (★) \(\Psi\le0\), the per-trace
terms \(\varphi\), the slice maxima \(M_L(A,B)\) and the deep-triple argument are
as in [twelve-omissions.md](twelve-omissions.md) and
[fourteen-omissions.md](fourteen-omissions.md). Assume \(m\le16\).

## Closure facts at budget at most sixteen

Exact minima over union-closed \(P\) (lower traces free), replayed by both
programs:

| configuration | minimum number of omissions |
|---|---|
| missing five / two missing fives | 11 / 17 |
| missing deep triple (all four four-extensions missing) | 13 |
| present deep triple | 16 |
| two deep triples | 19 |
| deep triple and a further missing four | 15 |
| deep triple and a missing five | 17 |
| *star*: all fifteen triples through one isolate \(x\) | 15 |
| star and a missing four or five | 16 |

Hence at \(m\le16\): \(f\le1\) (and \(f=1\Rightarrow a\ge4,d\ge6\)); there is at
most one deep triple and then \(f=0\); a present deep triple occurs only in the
rigid configuration of exactly sixteen omissions; a star occurs only with
\(d\ge15\), \(a\le1\), \(f=0\) and no deep triple. Every nondeep triple lies in a
present four that lies in a present five, so \(h\ge4\), and \(h\ge5\) if it is
present. A singleton lies in a present triple unless it is the centre of a star.
A pair lies in a present triple (so \(h\ge5+[\cdot\in P]\)) or is
**exceptional**; exceptional pairs have \(h\ge4+[\cdot\in P]\).
\(E_{\max}(d)\) is as in the fourteen-omission note; in addition
\(E_{\max}(15)=E_{\max}(16)=6\).

## The antichain bound

Call a trace \(T\) of rank at most three **low** if \(B_T\neq\varnothing\).
Let \(A_1\) be the low traces with \(h(T)\ge5\). By (H) no member of \(B\) lies
strictly below a member of \(B_T\) for \(T\in A_1\). If \(T'\subsetneq T\) were
both in \(A_1\), then for \(Y\in B_{T'}\), \(X\in B_T\) the member \(X\cup Y\) has
trace \(T\) and contains \(Y\) strictly. So **\(A_1\) is an antichain.** Its triples
are present triples. By the LYM inequality,
\(n_3/35+n_2/21+n_1/7+n_0\le1\) with \(n_3\le 35-d\), so
\(|A_1|\le 35-d+\tfrac{21}{35}d=35-0.4d\).

Every \(T\in A_1\) has \(|B_T|\le1\) and \(\varphi(T)\ge-1\), except that a
present exceptional pair has \(\varphi\ge-2\). The other low traces have
\(h\le4\): missing triples (\(\varphi\ge-1\) if \(|B_T|\le1\), else
\(\ge-(L/4+1)\)) and missing exceptional pairs (\(\ge-1\), or \(\ge-(L+1)\) if
repeated). Traces with \(B_T=\varnothing\) have \(\varphi\ge0\). Hence, with
\(t\) repeated missing triples, \(E\) exceptional pairs and \(r\) repeated ones,
\[
 \sum_{|T|\le3}\varphi(T)\ \ge\ -(35-0.4d)-E-d-t\frac L4-rL,
\]
\[
 \Psi\ \ge\ 32+4L-a-2f-0.6d-E-t\frac L4-rL. \tag{A}
\]
As before, repeated exceptional pairs are pairwise disjoint and their \(5r\)
triples have empty slices, so \(t\le d-5r\) (a deep triple weakens this to
\(t\le d-4r\)).

## Ordinary configurations

Without a deep triple, present deep triple or star, (A) with \(d\le m-a-f\),
\(E\le E_{\max}(d)\) and \(t\le d-5r\) is positive for every admissible tuple and
\(L\ge5\); the minimum is \(16.4\) at \(d=16\), \(E=6\), and the coefficient of
\(L\) is \(4-t/4-r\ge0\).

## A missing deep triple \(T_0\)

There are at most three further omissions, none a five. If \(B_{T_0}\) has
height at most two, (A) applies with \(a\ge4\), \(d\le12\), \(E\le3\),
\(t\le d-4r\), giving at least \(17.8+L\) (at \(a=4\), \(d=12\), \(E=3\),
\(r=0\); replayed over all tuples).

If \(B_{T_0}\) has height three, use the weighted inequality of the
fourteen-omission note (isolates of \(T_0\) weight 2, of \(J=I\setminus T_0\)
weight 1, leaves \(1/L\)). Every avoiding trace lies in \(T_0\) or has at least
three points of \(J\); the latter traces of rank four (\(J\) and the twelve
\(J\)-triple-plus-one fours) are present, since omitting one needs four more
omissions. The extra omissions are side triples (\(c=1\)), mixed triples
(\(c=-1\)), \(J\)-triples (\(c=-3\)) and at most two fours with two points of
\(T_0\) (\(c=3\)), each such four requiring a missing mixed triple. So the
\(P\)-side is at least \(128-31-5=92\). At most two pairs of \(T_0\) are
exceptional (three would need twelve side triples). At most one \(J\)-triple is
repeated: two repeated \(J\)-triples would join to the present four \(J\), which
has \(h=4\). Hence the weighted sum is at least
\[
 P\text{-side}-40+L\Bigl(11-\tfrac94-\tfrac98-\tfrac32-3\Bigr)\ \ge\ 52+\tfrac{25}8L>0
\]
(the \(-3L\) only when a repeated \(J\)-triple exists, in which case the
\(P\)-side is at least \(98\)).

## A present deep triple

Exactly: \(T_0\in P\), its four fours and twelve side triples missing
(\(a=4\), \(d=12\), \(f=0\)). Now \(h(T_0)=4\), so \(T_0\) is a low trace outside
\(A_1\) with \(\varphi\ge-(L/4+1)\), and the three pairs of \(T_0\) have \(h\ge4\)
(they behave like exceptional pairs; the three true exceptional pairs, if any,
come from the missing triples, so at most six such pairs). Two repeated pairs of
\(T_0\) would join to \(T_0\) (\(h=4\)): at most one is repeated, and it empties
\(T_0\) and its four side triples. With \(n_3\le22\),
\(|A_1|\le35-0.4\cdot13\), and
\[
 \Psi\ge 67+4L-4-29.8-6-13-\frac{(13-5r)L}4-rL\ge 14.2+\frac34L>0 .
\]

## A star

All fifteen triples through \(x\) are missing, \(d\in\{15,16\}\), \(a\le1\),
\(f=0\). The fours through \(x\) give \(h(\{x\})\ge4\).

* If \(\{x\}\) is repeated (\(B_{\{x\}}\) has a strict pair \(X\subsetneq X'\)),
  then for any avoiding member \(Z\) with trace \(T'\not\subseteq\{x\}\),
  \(X\subsetneq X'\subsetneq X'\cup Z\) forces \(h(\{x\}\cup T')\le3\). Ranks three
  and four through \(x\) have \(h\ge4\) unless the four is the (single) extra
  missing four \(F\ni x\). So the only low traces are \(\varnothing\),
  \(\{x\}\) and possibly the present triple \(F\setminus\{x\}\):
  \(\Psi\ge67+4L-1-1-(2L+1)-1=63+2L\), using
  \(\varphi(\{x\})\ge2-M_L(2,1)=-(2L+1)\).
* Otherwise \(\varphi(\{x\})\ge-3\) (present: \(|B_{\{x\}}|\le1\)) or \(\ge-1\).
  The six pairs through \(x\) are exceptional; repeated ones are disjoint, so
  \(r\le1\). (A) with an extra \(-2\) for \(x\) gives
  \(\Psi\ge 32-9.6-6-2+(4-(16-5r)/4-r)L\ge14.4\).

Every case contradicts \(\Psi\le0\) or the weighted inequality. ∎

## What remains at seventeen

At \(m=17\), (A) with \(t=d=17\) has negative slope, so the join restriction
(two repeated triples meeting in two points need a missing union four) must be
used for \(t\); new configurations (deep triple with a missing five, star with
extra fours, \(J\) missing next to a deep triple) also appear. These are open.

## Replay

```sh
python replay-sixteen-budget.py
node replay-sixteen-budget-independent.mjs
```

Logs: `sixteen-budget.log`.

## Lean (kernel-checked pieces)

[`FranklSixteenBookkeeping.lean`](../../../lean/FranklSixteenBookkeeping.lean)
(log `logs/FranklSixteenBookkeeping.log`, clean `-DwarningAsError=true`
build, audits `propext`, `Classical.choice`, `Quot.sound`) checks:

* (H) for \(A_1\) (`chain_free_of_five_above`);
* the antichain property of \(A_1\) from union closure (`low_traces_antichain`);
* the LYM bound \(5|A_1|\le105+2n_3\) on seven points (`low_antichain_card`,
  via Mathlib's LYM inequality);
* the final inequalities of the ordinary, deep (heights two and three),
  present-deep and star cases, and \(M_L(2,1)\le2L+3\).

The closure minima, the values \(E_{\max}(d)\), and the assembly of the
per-trace bounds into (A) are still written and computed, not kernel-checked.
