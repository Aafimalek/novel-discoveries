# Budget seventeen: where the weighted-sum method stops

**Status: budget 17 is open.** C1 is excluded by the
[both-tall proof](seventeen-c1.md) and the
[short-slice proof](seventeen-c1-short.md). The weighting obstruction below
concerns one fixed weighting that handles two tall slices without coupling.

## Status table at budget seventeen

| configuration | status |
|---|---|
| C1, both slices tall | excluded: [seventeen-c1.md](seventeen-c1.md) |
| C1, at most one slice tall | excluded: [seventeen-c1-short.md](seventeen-c1-short.md) |
| C2, both slices tall | excluded: [seventeen-c2.md](seventeen-c2.md) |
| C2, at most one slice tall | excluded: [seventeen-c2-short.md](seventeen-c2-short.md) |
| ordinary, star, present deep, short deep slice, deep + missing five, two missing fives | open |

This note records why the method of
[sixteen-omissions.md](sixteen-omissions.md) does not extend as is. The
configuration facts below are **computed** (two independent checkers, log
`seventeen-configs.log`). The weight analysis is **written** and has not
been replayed. Notation is that of [twelve-omissions.md](twelve-omissions.md)
and [fourteen-omissions.md](fourteen-omissions.md).

## What changes at seventeen

Up to sixteen omissions the only low trace (rank at most three) that can
have \(h\le3\) is a missing deep triple \(T_0\), so \(B_{T_0}\) is the only
low slice that can have height three. Every other low slice has height at most
two and costs \(O(L)\) by the slice maxima \(M_L(A,B)\). The deep-triple case
was closed by reweighting: isolates of \(T_0\) get weight 2, isolates of
\(J=I\setminus T_0\) get weight 1, and leaves get weight \(1/L\). With these
weights, every member of \(B_{T_0}\) scores at least 1.

A missing deep triple costs 13 omissions. With four more, a second trace
\(R\) of rank four, a missing four with \(h(R)=3\), can sit beside \(T_0\).
Then \(B_R\) may also have height three:

* **C1.** \(T_0\) deep, \(J\) and three of the four \(J\)-triples missing,
  \(R=J\).
* **C2.** \(T_0\) deep, \(R=\{t\}\cup Q\) missing for a point \(t\in T_0\) and
  a \(J\)-triple \(Q\), together with three of the triples of \(R\).

`check-seventeen-configs.py` and `check-seventeen-configs.mjs` build explicit
instances: two exceptional pairs inside \(T_0\), eight side triples, and the
extras above. They confirm that each instance omits exactly 17 traces of rank
three to five, that the source-trace family is union-closed, and that
\(h(T_0)=h(R)=3\).

## Why one weighting cannot cover C1

A union-closed slice of height three can have about \(L^2/2\) members, for
example \(W\), \(W\setminus\{i\}\), \(W\setminus\{i,j\}\). So a weighted sum
can absorb such a slice only if every member's score is nonnegative.
Let isolate \(i\) have weight \(w_i\ge0\) and the leaves have total weight
\(\beta\ge0\). The worst member has all leaves missing. For a member of trace
\(T\), the worst score is
\(\sum_{i\in T}w_i-\sum_{i\notin T}w_i-\beta\).

Both \(B_{T_0}\) and \(B_J\) may have height three. Requiring both worst
scores to be nonnegative and adding them gives \(-2\beta\ge0\). Hence
\(\beta=0\), and the inequalities force
\(\sum_{T_0}w=\sum_Jw\). The leaf inequalities are then lost, so a slice of
height two costs its full size, up to \(L+1\) members, instead of \(O(1)\)
per member.

In C1 two exceptional pairs \(p,p'\subset T_0\) and the three missing
\(J\)-triples may all repeat, and each slice may reach \(L+1\) members.
Balancing those costs against the gain from \(B_I\) requires
\(w_v+w_{j_4}>1\) after normalizing \(\sum_{T_0}w=\sum_Jw=1\). Here
\(v=p\cap p'\) and \(J\setminus\{j_4\}\) is the present \(J\)-triple. That
choice makes the score of the five
\((J\setminus\{j_4\})\cup(T_0\setminus\{v\})\) negative. This five is an
allowed avoiding trace with \(h=3\), so its slice can also have height three.
So no weighted sum of the frequency inequalities closes C1. A new structural
input is needed, for instance:

* a bound on the height-three slices \(B_{T_0}\), \(B_J\) and the five slices
  from the leaf structure of the unions \(X\cup Y\in B_I\);
* the strict chains through the grid \(X_i\cup Y_j\) and the top
  \(U\setminus\{s\}\) (any strict chain
  \(X_1\subsetneq X_1\cup Y_1\subseteq\cdots\subseteq X^\ast\cup Y^\ast\)
  of length six in \(B\) is forbidden);
* the source inequality \(|P|\le|B|\).

## C2 is not obstructed

In C2 the two tall traces \(T_0\) and \(R=\{t\}\cup Q\) meet in \(t\). Take
weights \(w_t=1\), \(3/2\) on the other two points of \(T_0\), 1 on the
points of \(Q\), 0 on the point \(j_0\in J\setminus Q\), and leaf total
\(\beta=1\). Then the members of both tall slices score at least 0. When both
slices are tall, every avoiding trace \(T'\) must satisfy two conditions.
First, \(T'\subseteq T_0\) or \(|T'\cap J|\ge3\). Second, \(T'\subseteq R\)
or \(|T'\setminus R|\ge2\). The only low traces left are \(\varnothing\),
\(\{t\}\), \(T_0\setminus\{t\}\), \(T_0\) and \(Q\). The two pairs-or-triples
among them cost at most \(L/2+2\) each, against a gain of about \(8L\) from
\(B_I\). This is a written sketch only. With the routine extensions of the
sixteen-omission cases (ordinary, star, present deep triple, a deep triple
with a slice of height at most two, and a deep triple with a missing five),
it should leave C1 as the only open configuration at seventeen. None of this
has been written out in full or replayed.

## Replay

```sh
python check-seventeen-configs.py
node check-seventeen-configs.mjs
```
