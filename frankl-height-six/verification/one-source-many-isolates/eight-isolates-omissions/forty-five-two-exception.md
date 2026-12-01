# The six two-exception projection groups at budget 45 are empty

Assume a weak ground-minimal height-at-most-six Frankl counterexample
with one forcing source, exactly eight isolates, and at most 45
missing source-containing traces of rank at least three. Write
$a,b,c,d$ for the numbers of missing fours, fives, sixes and triples,
respectively. An exceptional triple is one whose five four-extensions
are all missing. There cannot be exactly two exceptional triples
in any of the six groups

| Missing fours $a$ | Projected upper bound on missing triples |
| ---: | ---: |
| 14 | 20 |
| 15 | 19 |
| 16 | 18 |
| 17 | 17 |
| 18 | 16 |
| 19 | 15 |

The [budget-45 arithmetic projection](forty-five-projection.md)
lists these as all remaining groups with exactly two exceptional
triples. The [primary replay](budget45-two-exception-primary.log)
used the pinned incremental C++ projector and Python refinement.
Both gave zero candidates in all six groups. The independent
program below rules out even a relaxation of the necessary
conditions, with no orbit enumeration or refinement imports.

## Independent search and bounds

By the [two-six](forty-five-two-sixes.md) and
[three-or-more-six](forty-five-three-sixes.md) reductions, $c=0$
or $c=1$. The [isolate score](forty-two-structure.md) and
[budget-45 four-extension cuts](forty-five-four-extensions.md)
give a cost of at most $2L$ per exceptional triple. All other
lower-rank scores are nonnegative. The full avoiding slice gives
at least $8(L+1)$ and the missing fives and sixes cost at most
$2b+4c$. Since $L\ge4$ and $S\le0$, this gives $b+2c\ge12$.

For each case the replay sets $b_{\min}=12-2c$ and uses
$d_{\max}=\min(34-a,45-a-b_{\min}-c)$ as its triple cap.
Each missing four needs at least three missing triple children,
and each missing five needs at least four missing four children.
The independent program tests only these necessary incidence
conditions and that exactly two triples have all their four
extensions missing.

After relabeling, fix the first exceptional triple to $\{0,1,2\}$.
The other can be $\{3,4,5\}$, $\{0,3,4\}$, or $\{0,1,3\}$,
according to whether their intersection has size zero, one,
or two. These are all possibilities, since mapping the common
part and the two exclusive parts separately extends to a
permutation of the eight labels. Force all four-extensions of
both triples to be missing. Branch on one undecided four at a
time, setting it either missing or present. As soon as a
nonexceptional triple has four missing extensions, force its
remaining extension present. Reject a third exceptional triple.

At a partial decision, let $k$ be the number of further four
holes to place and let $m_T$ be the current hole degree of
triple $T$. For each $h=1,\ldots,5$, the final incidence count
among at most $d_{\max}$ missing triples is bounded above by

$$
 h d_{\max}+\sum_T \max(0,m_T-h)+4k.
$$

The current contribution uses at most $h$ per selected triple
plus the sum of all excess incidences, and each new four adds
four triple incidences. A valid completion needs at least $3a$.

A five has no possibility of being missing if at least two of
its four children are already present. It also has no such
possibility if its current missing count is more than $k$
below four. For every other five its deficit is the number
of further missing children it needs to reach four, or zero
if it already has four. The sum of the $b_{\min}$ smallest
deficits is a necessary lower bound on further incidences.
For each still-undecided four, count the adjacent viable fives
that have positive deficit. The sum of the $k$ largest such
counts is an upper bound on the useful incidences available.
A branch with lower bound exceeding this upper bound is impossible.

This exhausts every possible four-hole mask in the relaxation.
It has no survivors in 36 case checks. The remaining budget-45
groups are outside this result.

## Replay

The pinned primary commands and artifact hashes are in
[the primary receipt](budget45-two-exception-primary.log).
From this directory, the independent replay uses a fresh
scratch directory:

    ulimit -v 2500000
    nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror \
      verify-budget45-two-exception.cpp -o "$WORK/verify-budget45-two-exception"
    timeout 65 nice -n 10 "$WORK/verify-budget45-two-exception"

The [independent receipt](budget45-two-exception-independent.log)
records the compiler and executable hashes, each case count,
the time cap, and the exact results.
