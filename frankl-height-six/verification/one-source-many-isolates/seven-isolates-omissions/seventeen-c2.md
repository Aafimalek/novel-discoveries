# Budget seventeen, configuration C2: both tall slices excluded

**Status: written proof + two independent exact replays; not Lean.** This
excludes configuration C2 of [seventeen-obstruction.md](seventeen-obstruction.md)
when both slices \(B_{T_0}\) and \(B_R\) have height three. The notation is that of
[twelve-omissions.md](twelve-omissions.md). The weights are the ones sketched in the
obstruction note. Unlike C1, a single fixed weighting works here, because the two tall
traces meet in a point.

## The configuration

Let \(T_0=\{t,t_1,t_2\}\) be a missing deep triple. Its four fours and eight side
triples are missing, two side triples for each \(j\in J\). Let \(R=\{t\}\cup Q\), where
\(Q\subset J\) is a \(J\)-triple and \(j_0\) is the point of \(J\setminus Q\). The four
\(R\) is missing, together with three of its four triples \(Q\) and
\(\{t,q,q'\}\). The other 54 traces of rank at least three are present. There are
\(3^4\) choices of side triples and 4 choices of the present triple of \(R\). Of these
324 instances, all 324 give a union-closed \(P\). In each one, \(h(T_0)=h(R)=3\).

## Structure

As in [seventeen-c1.md](seventeen-c1.md) (S1), suppose the slice of a trace \(T_*\) has
height three. Then a \(B\)-trace \(T'\not\subseteq T_*\) must satisfy
\(h(T_*\cup T')\le2\): a strict chain of three members in the tall slice, followed by
\(W_*\cup Z\), has four members, and the \(P\)-traces above add \(h(T_*\cup T')\). Applied
to \(T_0\) and to \(R\), this leaves only a few traces of rank at most four:
\(\varnothing\), \(\{t\}\), \(\{t_1,t_2\}\), \(T_0\), \(Q\), \(R\), and the six fours
\(\{j_0,q,q',t_i\}\). All other \(B\)-traces have rank at least five.

## The weights

Use isolate weights \(w_t=1\), \(w_{t_1}=w_{t_2}=\tfrac32\), \(w_q=1\) for
\(q\in Q\), \(w_{j_0}=0\), and leaf weight \(1/L\) each, so \(\beta=1\). A member of
trace \(T\) missing \(\mu\) leaves scores \(c(T)+1-2\mu/L\) with \(c(T)=2w(T)-7\). Then
\(c(T_0)=c(R)=1=\beta\), so **every member of either tall slice scores at least
zero**. No bound on the size of the tall slices is needed. Every allowed trace of rank at
least five has \(c\ge2\).

Every other slice is bounded by its height \(6-h(T)\) from (H). The replays compute
\(h(T)\) exactly from \(P\). For a trace of rank at most two whose membership in \(P\) is
unknown, they take the worse of the two cases. The per-slice bounds are:

* height \(\le0\): empty;
* height 1: one member, costing at most \((\beta-c(T))_+\);
* height 2: cost at most \(M_L(-c(T)-\beta,2\beta)^+\);
* height 3: allowed only when \(c(T)\ge\beta\), which holds for exactly \(T_0\) and \(R\).

A missing trace of rank at most two also changes the \(P\)-side by \(-(c(T)+\beta)\).
That term is included. The \(P\)-side is
\(128\beta-\sum_{T\notin P}(c(T)+\beta)\). \(U\setminus\{s\}\) and the \(C_\ell\) give
\((c(I)+\beta)(L+1)-2\beta=8L+6\).

## Result

For every instance and \(5\le L\le60\), the weighted sum is at least
\(628/5\), with the minimum at \(L=5\). For the tail, use
\(M_L(A,B)\le L\,g(A,B)+|A|+B\). Over all instances the sum is then at least
\(\tfrac{25}{4}L+82\), which is positive for every \(L\). This contradicts the
weighted frequency inequality, so C2 with both slices tall is impossible. ∎

Heuristically, the costly slices are \(\{t_1,t_2\}\) and \(Q\) (each
\(M_L(0,2)\approx L/2\)) and the six fours \(\{j_0,q,q',t_i\}\) (each about \(L/8\)).
Together they cost about \(1.75L\), against \(8L\) from \(B_I\).

## Replay

```sh
python replay-seventeen-c2.py 60
node replay-seventeen-c2-independent.mjs 30
```

The JavaScript program re-derives the instances, computes heights by its own recursive
chain search, and maximizes \(M_L\) over every member count. It checks the same linear
tail bound with its own code. Log: `seventeen-c2.log`.

## Scope

Only the case where both slices are tall is covered. With at most one tall slice, more
traces can occur in \(B\). For C1, an exploratory grid search found no fixed weighting
of the form (constant on \(T_0\), constant on \(J\), uniform leaves) that gives a
positive \(L\)-coefficient in the one-tall and no-tall subcases. That search is not a
replayed claim. The one-tall and no-tall subcases of C1 and C2 are open.
