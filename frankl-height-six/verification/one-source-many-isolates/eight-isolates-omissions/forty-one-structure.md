# Three reductions at the 41-omission budget

This extends the [40-omission exclusion](forty-omissions.md) to structural
reductions under the same hypotheses. Assume a weak ground-minimal
height-at-most-six Frankl counterexample with one forcing source,
eight isolates, and \(L\ge4\) leaves. Let \(P\) be the exact isolate traces
of the source-containing members, \(B\) the source-avoiding members,
and \(b_T\) the number of members of \(B\) with exact isolate trace \(T\).
Suppose \(d+a+b+c\le41\), where \((d,a,b,c)\) are the counts of missing
\(P\)-traces at ranks 3, 4, 5 and 6. Ranks 7 and 8 are present. Then

1. At most one six is missing.
2. Every present four has a present five-extension.
3. Some four extending each pair is present.

The [41-omission proof](forty-one-omissions.md) uses these reductions.
This is a written proof. The
companion replay independently checks the finite equality pattern in
the first reduction.

Use the same isolate score
\[
 S=\sum_{T\subseteq I}(b_T-\mathbf 1_{T\notin P})(2|T|-8)\le0.
\]
A chain consisting of present \(P\)-traces that contain \(T\) gives,
respectively, the caps \(L+1,1,0\) for \(b_T\) when it has length
4, 5 or 6. Rank eight supplies at least \(8(L+1)\); each missing
five or six can subtract at most 2 or 4. A negative contribution
from an absent rank below four requires a repeated exact slice.
For two distinct members of an equal-trace slice, union closure
gives a proper comparable pair in the same slice. Joining the larger
member with a member with a new trace element makes a strict
three-member avoiding chain. This is impossible below a present
four-member source-containing chain.

## Two missing sixes

Use the incidence bounds from the [39-omission proof](thirty-nine-omissions.md#chains-through-budget-39).
Two missing sixes with at most four common points already force
\(2+10+19+10=41\) holes. In fact the first six has at least ten
missing fours and the second has at least nine missing fours outside
the first. Each of those nine requires at least two missing triples
outside the first, as such a four has at most one triple in the first.
This supplies an additional missing triple. Thus the two sixes must
share a five \(U\). Write them \(U+x,U+y\).

The incidence bounds now give \(b\ge9,a\ge15,d\ge14,c\ge2\),
so \(a\le16\). Neither six has six missing fives inside it.
That would force at least twelve missing fours in that six, since a
four belongs to at most two fives inside a six. Including the other
six's at least ten fours and subtracting at most five shared fours
would give \(a\ge17\). Each six therefore has exactly five
missing fives. One of the sixes must have exactly ten missing fours,
because two with at least eleven each also force \(a\ge17\).

Within the six with exactly ten missing fours, the five missing
fives need twenty incidences with them. Every missing four therefore
lies in exactly two of those fives, and the ten fours are their
pairwise intersections. If \(U\) were present, all these intersections
would contain the outer point, so none could be shared with the
other six. If \(U\) is absent, only the four intersections that
involve \(U\) can be shared. Thus at most four fours are shared.
It follows from \(a\le16\) that each six has exactly ten missing
fours and that exactly four are shared. These four are obtained
from \(U\) by deleting one of the same four points of \(U\) on
both sides. Write \(w\) for the fifth point. Each six's ten
missing fours and five missing fives all contain \(w\).

Equality now exhausts the budget: \((d,a,b,c)=(14,16,9,2)\).
Each six needs at least ten internal missing triples and the other
six needs at least four missing triples with its outer point, by
the incidence bound above, so each six has exactly ten internal
missing triples. Those triples supply thirty incidences with the
missing fours in their six. Each has degree at most three, with
degree three only for triples containing \(w\). Hence the ten
internal holes are exactly the ten triples through \(w\) in
each six. The two sets of triples overlap in six triples, giving
all fourteen missing triples. Thus every missing trace of rank
at least three avoids the unique outside point \(z\notin U+x+y\).

Any present triple extends to a length-six \(P\)-chain by
introducing \(z\) by rank four. Any absent triple extends to a
length-five \(P\)-chain by introducing \(z\) at rank four.
Every smaller trace extends to a present triple containing \(z\).
The corresponding caps make the entire score at ranks below four
nonnegative. This leaves \(S\ge8(L+1)-18-8>0\), a contradiction.

## A present four with no present five-extension

If this four is \(A\), all four fives extending it are missing.
The sixteen single-replacement fours, each formed by replacing one
point of \(A\) by one outside it, are then missing. Their forty-eight
necessary triple incidences force \(d\ge20\), since only the four
internal triples of \(A\) have degree four and the other degrees
are at most two. The budget leaves at most one additional hole above
the forced lower bounds \((d,a,b,c)\ge(20,16,4,0)\). No six can
be missing, as that also needs five missing fives. A present four
\(Q\ne A\) has at most one five-extension in common with \(A\), since
a shared extension equals \(A\cup Q\).
Thus each present \(Q\ne A\) has a present five-extension even
after allowing the one extra missing five.

A noninternal triple has at most two four-extensions in the sixteen
single-replacement fours and at most one further missing extension,
so it has a present four-extension different from \(A\). A trace of
rank at most two has a noninternal triple-extension. These traces
have nonnegative contributions by the length-five and length-six
chain caps. Each internal triple has the four-member \(P\)-chain
starting at \(A\) and continuing through ranks six, seven and eight.
If two absent internal slices repeated, the join obstruction would
apply. Each such slice can subtract at most \(2L\), and at most
one can subtract anything. If \(r\) internal triples are missing,
the 48 incidences also give \(48\le4r+2(21-r)\), so \(r\ge3\).
The one possible present internal triple can subtract at most 2
because its slice has a length-five cap. With at most five missing
fives, \(S\ge8(L+1)-2L-2-10>0\).

## A pair with the full four-star missing

Suppose all fifteen fours over a pair \(U\) are missing. At most
one of the six triples over \(U\) can be present. If all six are
absent, each four needs at least one other triple missing, giving
\(d\ge21\). If one is present, each of its five four-extensions
requires both other triples missing, giving \(d\ge25\). The other
triples are unique to each four because union with \(U\) recovers
that four. In either case at most five holes remain beyond the
15 fours and 21 triples. Also \(U\) is absent: if it were
present, all thirty other triples of the star fours would have to
be missing by union closure.

Let \(g\) be the number of missing fours outside this star. Then
\(g+b+c\le5\). If \(b\ge3\), then \(g\le2\). A missing five
has at least four missing four-subtraces, so with \(g\le2\)
it contains \(U\) and needs at least one outside-star missing four.
Such a four can occur in at most one five containing \(U\), since
that five has to equal its union with \(U\). Thus \(b\le g\le2\),
a contradiction. Consequently \(b\le2\) and \(c=0\).

An exceptional triple has all five four-extensions missing. Any
exceptional triple outside the six core triples \(U+i\)
needs at least four of its four-extensions outside the star. Two
distinct triples share at most one four-extension so there is at
most one such exceptional triple, since \(g\le5\). Every smaller
trace other than \(U\) has a nonexceptional triple-extension:
some containing pair other than \(U\) has at least five triple
extensions that do not contain \(U\). These small traces and the
nonexceptional triples have nonnegative score by the chain caps.

An absent core slice (`U` or one of the six triples `U+i`) has
negative score only if it repeats. Two repeated absent core slices
would contradict the join obstruction. For two core triples, take
the upper member of a comparable pair in one slice and join a member
in the other. If one slice is over `U`, use its comparable pair and
a member with a triple trace. The join has rank at most four, and
a containing four has a present five-extension because \(b\le2\).
This gives a four-member \(P\)-chain from rank five through rank
eight, contradicting the three-member avoiding chain.

The one possible negative absent core slice costs at most \(4L\).
The one possible present core triple has a length-five chain and
costs at most 2. The one extra exceptional slice costs at most
\(2L\) by the same length-four cap (a present exceptional triple
would have a length-five cap). Thus \(S\ge8(L+1)-4L-2-2L-4>0\).

## Replay

Run `python3 replay-forty-one-shape.py` in this directory. It checks
the equality case after fixing the two missing sixes by symmetry, using
only exact subset operations. The replay used CPython 3.13.17 and the
script had SHA-256 `cac13c8939b6c7ffe1e79776a13f7bdb75f0267c3dd4a9164600852795b18ce0`. The [next proof](forty-one-omissions.md) applies the projected score
and exceptional-triple graph check with these reductions.
