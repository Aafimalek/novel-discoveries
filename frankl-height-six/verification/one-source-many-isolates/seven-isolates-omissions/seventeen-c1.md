# Budget seventeen, configuration C1: both tall slices excluded

**Status: written proof + two independent exact replays; not Lean.** This
excludes configuration C1 of [seventeen-obstruction.md](seventeen-obstruction.md)
in the case where **both** slices \(B_{T_0}\) and \(B_J\) have height three. The
other budget-seventeen configurations are not covered here. The notation is that of
[twelve-omissions.md](twelve-omissions.md) and
[fourteen-omissions.md](fourteen-omissions.md).

The obstruction note shows that one fixed weighting cannot work. The weights below
depend on the counterexample, through the leaf sets of the two slice maxima. With
that freedom, the leaf frequency inequalities stay in the sum, and two new
structural facts bound the tall slices:

* a **coupling lemma**: each tall slice lies in a short interval below its maximum;
* a **tall-slice lemma**: an upper bound for the leaf-weighted cost of an
  intersection-closed family of rank three.

## The configuration

\(I=T_0\sqcup J\) with \(|T_0|=3\), \(|J|=4\). The 17 omitted traces of rank at least
three are: \(T_0\), the four fours \(T_0\cup\{j\}\), eight side triples (two of the three
triples \((T_0\setminus\{t\})\cup\{j\}\) for each \(j\in J\)), \(J\), and three of the four
\(J\)-triples. The present \(J\)-triple is \(Q_*\). All fives, sixes and \(I\) are present,
and so are the mixed triples \(\{t,j,j'\}\) and the fours other than \(J\) and the
\(T_0\cup\{j\}\). Then \(h(T_0)=h(J)=3\). Assume that \(B_{T_0}\) and \(B_J\) both have
height three. Let \(W_0\) and \(W_J\) be their maxima, and identify every member of
\(B\) with its leaf set when the trace is fixed.

## Structure from the height bound

**(S1) Traces.** If \(X_1\subsetneq X_2\subsetneq W_0\) lie in \(B_{T_0}\) and
\(Z\in B\) has trace \(T'\not\subseteq T_0\), then \(W_0\cup Z\) is strictly
larger and has trace \(T_0\cup T'\). If \(|T'\cap J|\le2\), that trace is a missing
four \(T_0\cup\{j\}\) or a present five. Either way there are three more \(P\)-traces
above it, so the chain has seven members. Hence every \(B\)-trace lies in \(T_0\)
or meets \(J\) in at least three points. Symmetrically, \(J\cup T'\) is a present
five when \(|T'\cap T_0|=1\), so every \(B\)-trace lies in \(J\) or meets \(T_0\)
in at least two points. The only traces of rank at most three that can occur in
\(B\) are therefore \(\varnothing\), the pairs of \(T_0\), \(T_0\), the
\(J\)-triples and \(J\). Every other \(B\)-trace has rank at least five, at least two
points in \(T_0\) and at least three in \(J\).

**(S2) Coupling.** For every \(X\in B_{T_0}\), the member \(X\cup W_J\) has trace
\(I\) and lies above the chain \(Y_1\subsetneq Y_2\subsetneq W_J\). If it missed two
leaves \(\ell,\ell'\), then
\(Y_1\subsetneq Y_2\subsetneq W_J\subsetneq X\cup W_J\subsetneq C_\ell\subsetneq U\setminus\{s\}\subsetneq U\)
would have seven members. So \(|\Lambda\setminus(X\cup W_J)|\le1\), and symmetrically
\(|\Lambda\setminus(Y\cup W_0)|\le1\) for \(Y\in B_J\).

Write \(P_0=W_0\setminus W_J\), \(Q_0=W_J\setminus W_0\), \(C=W_0\cap W_J\) and
\(E=\Lambda\setminus(W_0\cup W_J)\), with sizes \(p,q,c,e\). By (S2), \(e\le1\). For
\(X\in B_{T_0}\) put \(R_X=W_0\setminus X\). Then (S2) says exactly
\(|R_X\cap P_0|\le 1-e\), and similarly \(|R'_Y\cap Q_0|\le1-e\) for
\(R'_Y=W_J\setminus Y\).

## The weighted inequality

Give each isolate of \(T_0\) the weight \(a\), each isolate of \(J\) the weight
\(b=3\), and each leaf the weight \(\beta/L\) with \(\beta=5\). Choose
\[
 3a-4b=\sigma:=\beta\,\frac{q-p}{L},\qquad\text{so } a=\frac{12+5\rho}{3},\ \rho=\frac{q-p}{L}\in[-1,1].
\]
Adding the frequency inequalities with these weights gives \(\sum_X\mathrm{sc}(X)\le0\),
where a member with trace \(T\) missing \(\mu\) leaves has score
\(\mathrm{sc}=c(T)+\beta(1-2\mu/L)\) and \(c(T)=2w(T)-(3a+4b)\). Since
\(\sum_{T\subseteq I}c(T)=0\), the source-containing members contribute
\[
128\beta-\sum_{T\notin P}(c(T)+\beta)=111\beta-11a+18b+\sum_{T\notin P,\ |T|\le2}\bigl(-c(T)-\beta\bigr).
\]
For \(a\in[7/3,17/3]\), every \(-c(T)-\beta\) with \(|T|\le2\) is nonnegative, and so is
\(c(T)-\beta\) for every rank-five or rank-six trace allowed by (S1). The replays check
these six linear conditions.

**Tall slices.** For \(X\in B_{T_0}\), \(\mu(X)=q+e+|R_X|\), and the choice of \(\sigma\)
gives \(\mathrm{sc}(X)=\beta(c-e-2|R_X|)/L\). Similarly
\(\mathrm{sc}(Y)=\beta(c-e-2|R'_Y|)/L\) on \(B_J\). Hence the two tall slices cost at
most \(\beta(\Gamma_0+\Gamma_J)/L\), where
\(\Gamma_0=\sum_X(2|R_X|-c+e)_+\).

**The other slices.** We use (H) and the height-two slice maxima
\(M_L(A,B)\):

* \(B_I\): \(U\setminus\{s\}\) and the \(C_\ell\) give \((3a+4b+\beta)(L+1)-2\beta\).
  Every other member scores at least \(3a+4b-\beta>0\).
* \(\varnothing\): \(h(\varnothing)\ge5\) through a mixed triple, so the net term is at
  least \(-2\beta\).
* Pairs of \(T_0\), with \(c=a-4b\). A pair lying in a present side triple has
  \(h\ge5+[\in P]\), so its net term is at least \(-2\beta\). At most two pairs are
  exceptional, meaning all four of their side triples are missing. They have
  \(h\ge4+[\in P]\), so each costs at most
  \(\max\bigl(2\beta,\ 4b-a+\beta,\ M_L(4b-a-\beta,2\beta)^+-(4b-a-\beta)\bigr)\).
* \(J\)-triples, with \(c=2b-3a\). Each missing one has \(h=4\) and costs at most
  \(M_L(3a-2b-\beta,2\beta)^+\). The present one has \(h\ge5\) and costs at most
  \((3a-2b+\beta)^+\).
* Rank five, rank six and \(I\): nonnegative.

## The tall-slice lemma

The complements \(\mathcal K=\{R_X\}\) form an intersection-closed family. It contains
\(\varnothing\), the complement of \(W_0\), and has no strict chain
\(\varnothing\subsetneq K_1\subsetneq K_2\subsetneq K_3\), because the slice has
height three. Its minimal nonempty sets \(\mathcal D\) are pairwise disjoint. Every
other nonempty \(K\in\mathcal K\) contains some \(D\in\mathcal D\), is maximal, and
meets every other such set in \(\varnothing\) or in a single member of
\(\mathcal D\). Moreover, \(K\cap D\in\{\varnothing,D\}\).

**Lemma A (projection).** \(\Gamma_0\le\Gamma^*(c,c-2)+(1-e)\,p\,\psi(c)\). Here
\(\Gamma^*(n,\tau)\) is the maximum of \(\sum_{K\in\mathcal K}(2|K|-\tau)_+\) over all
such families on \(n\) points, and \(\psi(c)=c+2\) for \(c\ge2\), \(\psi(1)=4\),
\(\psi(0)=2\).

*Proof.* Map \(K\mapsto K\cap C\). The image family is intersection-closed and has no
strict 4-chain. Given such a chain of images \(A_1\subsetneq A_2\subsetneq A_3\),
the sets \(K_1\cap K_2\cap K_3\subsetneq K_2\cap K_3\subsetneq K_3\) form a chain in
\(\mathcal K\). Since \(|K\cap P_0|\le1-e\), each \(K\) costs at most
\((2|K\cap C|-(c-2))_+\). If \(e=1\), the map is injective. If \(e=0\) and
\(A=K\cap C\) has at least two preimages, then \(A\in\mathcal K\). Since
\(\varnothing\subsetneq A\subsetneq A\cup\{\pi\}\), \(A\) is empty or minimal
nonempty in the image. Its preimages lie in \(\{A\}\cup\{A\cup\{\pi\}\}\), so there
are at most \(p+1\). The empty set and the minimal images, which are disjoint,
contribute at most \(\psi(c)\) per extra preimage. ∎

**Lemma B (rank-three families).** For all \(n\ge0\),
\(\Gamma^*(n,n-2)\le\Phi(n)\), where
\[
\Phi(n)=(2-n)_++2(n+2)+\mathrm{Sm}(n)+\mathrm{Lg}(n),\qquad
\mathrm{Lg}(n)=\begin{cases}0,&n<4,\\8n+\dfrac{8n^2}{n-1},&n\ge4.\end{cases}
\]
Here \(\mathrm{Sm}(n)=\max\bigl((n+4)^2/8,\,6(n+2)\bigr)\) for \(n\ge7\) and
\(\mathrm{Sm}(n)=N_s(n)(n+4)^2/8\) with \(N_s=0,1,2,3,4,2,3\) for \(n\le6\).

*Proof.* The empty set costs \((2-n)_+\). The disjoint sets of \(\mathcal D\) cost at most
\(n+2\), and we count that term twice. Give every other set \(K\) a **head**: a largest
\(D\subseteq K\) from \(\mathcal D\).

* *Big heads* (\(2|D|\ge n-2\)). Sets with head \(D\) meet pairwise exactly in \(D\),
  so their parts \(K\setminus D\) are disjoint. With \(|D|=n-\alpha\), their total cost
  is at most \(\alpha(n+4-2\alpha)\le(n+4)^2/8\). There are at most \(N_s(n)\) big
  heads. When \(n\ge7\) there are at most two, and if there are two, each term is at
  most \(3(n+2)\).
* *Small heads* (\(2|D|\le n-3\)). A costly \(K\) has \(|K|\ge(n-1)/2\) and costs at
  most \(2|K\setminus\mathrm{head}(K)|\). A point outside \(\bigcup\mathcal D\) lies
  in at most one \(K\). For \(D\in\mathcal D\), let \(k'_D\) count the costly
  small-head sets that contain \(D\) and do not have head \(D\). They meet pairwise
  exactly in \(D\). Their heads are distinct, since two such sets with the same head
  would meet in the head together with \(D\). Each head has at least \(|D|\) points
  and lies in the disjoint petals \(K\setminus D\), each of size at least
  \((n-1)/2-|D|\ge1\). Hence
  \(|D|k'_D\le\min\bigl(n-|D|,\ 2|D|(n-|D|)/(n-1-2|D|)\bigr)\). Summing, with at most
  four \(D\) of size above \((n-1)/4\), gives
  \(\sum_K|K\setminus\mathrm{head}(K)|\le n+4n^2/(n-1)+3n\). ∎

Exhaustive search confirms both lemmas for small sizes. \(\Gamma^*(n,n-2)=2,4,8,12,12,14,16\)
for \(n=0,\dots,6\), and Lemma A holds for \(p+c\le6\). The independent replay
enumerates every family for \(n\le4\). The bound is far from tight: the truth appears
to be about \((n+4)^2/8\). The slack is affordable here.

## The final inequality

Adding everything, \(\sum_X\mathrm{sc}(X)\) is at least
\[
111\beta-11a+18b+(3a+4b+\beta)(L+1)-2\beta-2\beta-T_0\text{-pairs}-J\text{-triples}
-\frac{\beta}{L}\Bigl(2\Phi(c)+(1-e)(L-c-e)\psi(c)\Bigr).
\]
This margin is concave in \(a\), hence in \(\rho\), since the \(M_L\) terms are convex.
For fixed \((L,c,e)\) it suffices to check the endpoints \(\rho=\pm(L-c-e)/L\).

* **Exact range.** For \(5\le L\le120\), every \(c\), every \(e\), and both endpoints,
  the margin is positive. Its minimum is \(304\tfrac16\), at \(L=c=6\).
* **Tail.** Use \(M_L(A,B)\le L\,g(A,B)+|A|+B\) with
  \(g(A,B)=\max_{0\le\kappa\le1}\kappa(A+B(1-\kappa))\). Also use
  \(2\Phi(c)+(L-c)(c+3)\le L^2/3+50L+324\), which follows from
  \(\max_c(Lc-\tfrac34c^2)=L^2/3\). Together they give
  margin \(\ge\kappa_1 L+\kappa_0-324\beta/L\), with \(\kappa_1\ge6.71\) and
  \(\kappa_0\ge168\) on \(a\in[7/3,17/3]\). This is positive for \(L\ge8\).

So \(\sum_X\mathrm{sc}(X)>0\), which contradicts the weighted frequency inequality. ∎

## Replay

```sh
python replay-seventeen-c1.py 120            # exhaustive lemmas, exact range, tail
node replay-seventeen-c1-independent.mjs 80  # raw enumeration n<=4, every (p,q), tail checks
```

The JavaScript program uses BigInt rationals. It enumerates every \((p,q)\) rather than
the \(\rho\)-endpoints, maximizes \(M_L\) over every slice size, and checks the tail
ingredients numerically (\(M_L\) bound on a grid, the \(\Phi\) quadratic bound for
\(L\le1500\)). Log: `seventeen-c1.log`.

## What remains at seventeen

This note covers only C1 with both slices tall. If exactly one of \(B_{T_0}\) and
\(B_J\) is tall, (S1) for that slice still holds, and its maximum couples to every
member of the other traces. The same adaptive weighting is the natural next step. The
configurations C2, ordinary, star, present-deep, short deep slice, deep plus a missing
five, and two missing fives are treated separately or remain open (see the
[status table](seventeen-obstruction.md)).
