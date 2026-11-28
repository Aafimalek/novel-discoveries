# Six isolates: exclusion of unary all-pair designs

**Written extension, independently audited; not a Lean endpoint.**
A weak ground-minimal height-six counterexample with exactly six
isolates, all source stars unary, and an all-pair omitted design
cannot have at least two sources. This does not address nonunary
stars, other omitted-block designs, or the one-source branch.

We use the definitions and the witness distinctions from the
five-isolate all-pair proof. Let k count sources, W=binom(k−2,2),
and m=k+4 be the nominal support of an ordinary anchored pair
fiber. The fixed cardinality lower bound is binom(k,2)+k+8,
and its nominal slack under H(m)=1+m+binom(m,2) is 4k+3.
For k=2 or 3 the ground size is respectively 10 or 12, so
the 12-element theorem after adjoining the empty set applies.
Below k≥4.

At any pair, a≥m−3 atoms by the general-h slack calculation,
and the isolate-only atom representative argument supplies at
least three proper raw submembers per exterior pair (two-star
witnesses). Consequently a fixed anchor's slack drops by at
least 3W. If k≥8 then 3W>4k+3, already impossible; the
difference increases for larger k.

For k=7 the residual slack is at most 1, less than m−1.
The refined atom bound forces full support and all singleton
atoms. Six proper co-isolate members per exterior pair give
6W=60>31, a contradiction. For k=6 the residual slack is 9,
less than 2m−3=17, giving a≥m−1 and at least five isolate-only
atoms per exterior pair. Thus 5W=30>27.

For k=5 the residual slack is 14<2m−3=15. We again have
a≥m−1, so there are five two-star witnesses per exterior pair.
The associated strong lists of absolute holes have the following
forms (using the same rank-two atom proof as at five isolates):
at full support at least five isolate singletons, or four plus
their complementary double atom; at support short by one
missing isolate z, the hole {z} and every {z,x}. No other
support is possible since a≥m−1. Any two such strong lists
give at least four distinct nonempty intersections:
- two full lists of at least five singletons share at least four;
- four singletons plus their double atom cover every singleton
  of a list with at least five singletons by intersection;
- two lists with four singletons either share four, share
  three and have an intersecting double giving a fourth, or
  share two and can recover unshared singletons with the doubles;
- one short list meets every singleton of a full list;
- when both lists are short and their misses differ, they yield
  all six singletons (for a third isolate x intersect {z,x}
  and {w,x}), and when misses agree their six listed holes agree.

Every exterior source can choose two distinct partners, giving
at least four one-star witnesses disjoint from the two-star ones.
For k=5 the count 5W+4(k−2)=27 exceeds original slack 23.

## The four-source case

Here m=8, W=1 and initial slack is 19. Three two-star witnesses
give residual slack 16<3m−6=18, so a≥m−2 and each pair has
at least four isolate-only atoms. Let M,N be the immediately
missing isolates in the raw maxima of any two partner blocks.
Take four isolate-only atoms from each block, and choose one
representative from each. The two sets of four distinct chosen
isolates have at least two common points. Each common point
belongs to a unique pair of atoms from the two lists, and
different common choices give different indexed pairs. These
pairs have distinct nonempty intersections since atoms are
disjoint on each side. After converting to absolute omissions
M∪A_i and N∪B_j, their intersections remain distinct: restrict
each to I minus (M∪N), where they equal A_i∩B_j. The atoms
themselves might be unavailable on the opposite side, but a
nonempty intersection is already contained in both supports.

Choose two distinct partners for each exterior source; this
gives at least two one-star witnesses per exterior source
from these intersections. Four two-star witnesses plus these
four one-star witnesses leave slack at most 11<2m−3=13, so
all pairs have strong lists and at least five isolate-only
atoms. The strong-list intersection proof above applies to any
two partners of an exterior source. We therefore get five
two-star and at least eight one-star witnesses, leaving slack
at most 6<m−1=7. Now every pair fiber has full support and
all eight singleton atoms.

From these full lists we get six two-star singleton deletions
from the unique exterior pair and twelve one-star mixed
singleton deletions (six per exterior source), a total of
18. Thus every compressed pair fiber and its true-support
complement have size at least H(8)−1=36. In such a complement,
after removing the empty member and eight singleton atoms
there remain at least 27 nonatoms. Every nonatom is a maximal
closed set of size at least two: a larger member would extend
the chain empty < singleton < nonatom to a forbidden four-chain.
Distinct nonatoms share at most one point, since their
intersection is closed and a size-at-least-two intersection
would be a nonatom properly below one of them. As a result
their occupied unordered point pairs are disjoint among the
nonatoms. Each occupies at least one pair; a member of size
at least three would occupy at least three, making a total at
least 29 > binom(8,2). Thus every nonatom is a pair, and at
least 27 of the 28 pairs occur as actual relative omissions.

In particular at least 14 of the 15 double-isolate holes occur
in the compressed exterior pair. Each lifts to the corresponding
proper raw member omitting those two stars and those two isolates.
They are distinct from the six single-isolate two-star witnesses.
These 20 two-star witnesses alone exceed the initial slack 19.
No actual family or other six-isolate design is claimed.
