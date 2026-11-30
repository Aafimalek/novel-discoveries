# Seven isolates require at least thirteen larger omissions

**Claim (written proof + two independent exact finite replays; not Lean).**
In the [one-source setup](../README.md), a weak ground-minimal counterexample
of height at most six with exactly seven isolates and one forcing source omits
at least **13** traces of rank at least three from \(P\). This supersedes the
budget-eight bound of [eight-omissions.md](eight-omissions.md); the first
unexcluded budget is now thirteen.

The new ingredient is to add the **leaf** frequency inequalities to the
isolate inequalities. Each leaf, like each isolate, lies in at most half of
the members. With the leaves weighted by \(1/L\) the cost of a repeated
missing triple drops from about \(L\) to about \(L/4\), and no union or
packing gains are needed below budget thirteen.

## Notation

\(I\) is the set of seven isolates, \(s\) the source, \(\Lambda\) the set of
\(L\ge5\) leaves, \(U=I\cup\{s\}\cup\Lambda\). Every source-containing member
contains \(\Lambda\), so it is \(T\cup\{s\}\cup\Lambda\) for its trace
\(T\in P\). \(P\) is union-closed and contains every six-subset of \(I\) and
\(I\). \(B\) is the family of source-avoiding members and \(B_T\) its exact
slice of trace \(T\). For \(X\in B\) let \(\mu(X)=|\Lambda\setminus X|\).
The source-avoiding top \(U\setminus\{s\}\) and the co-leaf maxima
\(C_\ell=U\setminus\{s,\ell\}\) are \(L+1\) distinct members of \(B_I\).
Write \(d,a,f\) for the numbers of missing triples, fours and fives (ranks
six and seven are never missing), and \(m=d+a+f\).

For a trace \(T\) let \(h(T)\) be the largest length of a chain of
\(P\)-traces all containing \(T\). A strict chain of \(B\)-members ending
at trace \(T\), followed by the members of such a \(P\)-chain, is a strict
chain (each \(P\)-member contains the source). Hence (height six)

* (H) every strict chain of \(B\)-members whose top has trace \(T\) has at most
  \(6-h(T)\) members; in particular the exact slice \(B_T\) has height at most
  \(6-h(T)\).

A union-closed slice of height one has at most one member. A slice of height
at most two has a maximum \(W\) with \(k\) leaves, and its other members are
\(W\setminus D_j\) for pairwise disjoint nonempty leaf sets \(D_j\) (two
proper members have union \(W\)); so \(|B_T|\le k+1\) and
\(\sum_{X\in B_T}\mu(X)\le |B_T|(L-k)+k\).

## The leaf-weighted inequality

Adding the seven isolate inequalities \(\sum_X(2\cdot1[i\in X]-1)\le0\) and
\(1/L\) times each of the \(L\) leaf inequalities gives, since
\(\lambda(X)=L-\mu(X)\),
\[
 \Psi:=\sum_{X\in\mathcal F}\Bigl(|X\cap I|-3-\frac{\mu(X)}{L}\Bigr)\le 0. \tag{★}
\]
Members of \(P\) have \(\mu=0\), and \(\sum_{T\subseteq I}(|T|-3)=64\).
Write \(\Psi=64+\sum_T\varphi(T)\) with
\[
 \varphi(T)=-\mathbf 1_{T\notin P}(|T|-3)+\sum_{X\in B_T}\Bigl(|T|-3-\frac{\mu(X)}L\Bigr).
\]

* \(\varphi(I)\ge 4+L(4-1/L)=4L+3\) from \(U\setminus\{s\}\) and the \(C_\ell\).
* For \(|T|\ge4\), \(T\neq I\): every \(B\)-term is \(\ge |T|-4\ge0\), so
  \(\varphi(T)\ge-1\) for a missing four, \(-2\) for a missing five, \(0\) otherwise.
* **Slice lemma.** If \(|T|=3\) and \(B_T\) has height at most two, then
  \(\sum_{B_T}\mu/L\le((k+1)(L-k)+k)/L=k+1-k^2/L\le L/4+1\). If \(|T|=2\) and
  \(B_T\) has height at most two, \(\sum_{B_T}(1+\mu/L)\le 2k+2-k^2/L\le L+2\).
  For height one the two sums are at most \(1\) and \(2\).

## Closure facts at budget at most twelve

Assume \(m\le12\). The following minima are over all union-closed \(P\)
containing the forced ranks; lower traces are free. They are proved by the
local counting indicated and replayed exactly by both programs.

1. A missing five \(V\) has at most one present four inside it (two fours of
   \(V\) have union \(V\)), and each missing four has at most one present
   triple. On \(K_5\) (triples of \(V\) are edges, fours are vertices) four
   vertices each need three missing incident edges, so at least six edges.
   A missing five costs at least \(1+4+6=11\). Thus \(f\le1\), and
   \(f=1\) forces \(a\ge4\), \(d\ge6\). Two missing fives cost at least 17.
2. Every present four has a present five above it (three five-extensions, at
   most one missing).
3. **No triple has all four four-extensions missing.** Each such four
   \(T\cup\{x\}\) needs two missing triples \(T\setminus\{t\}\cup\{x\}\), and
   these are distinct for different \(x\). With \(T\) missing that is
   \(1+4+8=13\) omissions; with \(T\) present, \(4+12=16\). Hence every triple
   lies in a present four, which lies in a present five, six and \(I\):
   \(h(T)\ge4\), and \(h(T)\ge5\) if \(T\in P\).
4. A singleton or the empty trace lies in one of at least fifteen triples, at
   most twelve missing; so it lies in a present triple and \(h\ge5\), or
   \(h\ge6\) if it is itself in \(P\).
5. A pair \(U_0\) is **exceptional** if all five triples containing it are
   missing. Otherwise it lies in a present triple and \(h(U_0)\ge5+[U_0\in P]\).
   An exceptional pair still has \(h(U_0)\ge4+[U_0\in P]\) by fact 3.
   Each exceptional pair accounts for five missing triples and each missing
   triple contains three pairs, so the number \(E\) of exceptional pairs
   satisfies \(5E\le3d\le36\), i.e. \(E\le7\).

## Per-trace bounds

By (H), the slice lemma and the facts above:

* present triple: \(h\ge5\), \(|B_T|\le1\), \(\varphi\ge-1\);
* missing triple: \(h\ge4\), height \(\le2\), \(\varphi\ge-(L/4+1)\);
* nonexceptional lower trace (rank 0, 1, 2): if present \(h\ge6\) and
  \(\varphi=0\); if missing \(|B_T|\le1\) and
  \(\varphi\ge(3-r)-(3-r)-1=-1\);
* exceptional pair \(U_0\): if present, \(|B_{U_0}|\le1\) and \(\varphi\ge-2\);
  if missing with \(|B_{U_0}|\le1\), \(\varphi\ge1-2=-1\); if missing and
  **repeated** (\(|B_{U_0}|\ge2\)), \(\varphi\ge1-(L+2)=-L-1\).

**Repeated exceptional pairs.** Let \(U_0\) be repeated. Two distinct members
of \(B_{U_0}\) give a strict pair \(X\subsetneq X'\) in that slice (their union
is above both). If \(Z\in B\) has trace \(T\supsetneq U_0\) with \(|T|=3\), then
\(X\subsetneq X'\subsetneq X'\cup Z\) ends at the missing triple \(T\), and
\(h(T)\ge4\) gives a chain of seven. So the five triples above \(U_0\) have
empty slices and \(\varphi=0\). If two repeated exceptional pairs met, the same
join with a member of the second slice would end at their union triple, again
a seven-chain. So the \(r\) repeated exceptional pairs are pairwise disjoint,
\(r\le3\), and the set \(N\) of triples above them has \(n=|N|\ge5r\).

## The bound

Summing, with \(E_o=E-r\) nonrepeated exceptional pairs,
\[
\Psi\ \ge\ 64+(4L+3)-a-2f-(35-d)-(d-n)\Bigl(\frac L4+1\Bigr)
 -(29-E)-2E_o-(L+1)r
\]
\[
 =\ 3+4L-a-2f+n-(d-n)\frac L4-E_o-rL .
\]
Use \(d\le12-a-f\), \(n\ge5r\) (the coefficient of \(n\) is positive) and
\(E_o\le7-r\):
\[
 \Psi\ \ge\ -4+L+a\Bigl(\frac L4-1\Bigr)+f\Bigl(\frac L4-2\Bigr)+6r+\frac{rL}4 .
\]
For \(L\ge5\) and \(f=0\) this is at least \(1\). For \(f=1\) fact 1 gives
\(a\ge4\), so it is at least \(-4+L+(L-4)+(L/4-2)\ge 5/4\). Every coefficient
of \(L\) is positive. Thus \(\Psi>0\), contradicting (★). ∎

The arithmetic is replayed over every admissible integer tuple
\((a,f,d,n,E_o,r)\); the minimum at \(L=5\) is exactly \(1\), attained only
by the crude parameter extreme \(d=12,E_o=7\) (which is not even realizable).

## What changes at thirteen

At \(m=13\) a triple can have all four four-extensions missing (fact 3 is
tight). Its slice may have height three, whose leaf-weighted cost is not linear
in \(L\), so (★) alone is no longer decisive there. The rest of the argument
has slack at \(m=13\) once \(E\) is bounded exactly.

## Replay

```sh
python replay-twelve-budget.py                 # ~20 s, exact
node replay-twelve-budget-independent.mjs      # ~2 s, independent method
```

Logs: `twelve-budget.log`. The Python program computes closure minima by
exhaustive branch and bound on all rank-3..5 traces, brute-forces every
union-closed height-two family on up to four leaves for the slice lemma and
checks the final inequality with fractions. The JavaScript program uses only
the local trace lattice of each forced hole (combined by Bonferroni), a
separate family brute force, and integer arithmetic scaled by four for every
\(5\le L\le400\) together with the slope.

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
