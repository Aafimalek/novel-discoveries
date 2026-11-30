# Growing auxiliary sets in the insertion-gap criterion

For every integer `k≥0`, the disjoint union of three chains of equal
length `n≥2k+3` has width exactly three. In both this poset and its
dual, every eligible ordered pair and every choice of at most `k`
auxiliary labels have a fibre with negative insertion-gap margin.
Here eligibility means incomparability, containment of the strict
predecessor sets, the chain-branch condition, and the weak global
inequality `3 c(a,b) ≤ 2 t` of the [local certificate](README.md#local-extension-certificates-for-the-dual-witnesses).
The proof below is written mathematics with exact finite controls.

For two disjoint chains of equal length `n≥2`, the minimum auxiliary
set size is exactly `floor((n−1)/2)`. For three chains of that length,
the minimum is between `floor((n−1)/2)` and `n−1`. These statements
concern the fibrewise criterion. Equal-chain heads themselves have
globally balanced counts by symmetry.

## The eligible pairs are chain heads

Write words in the letters `A,B,C` for linear extensions, with
the occurrences of each letter read as the successive elements of its
chain. Use just `A,B` for two chains. Incomparable elements belong
to distinct chains, and containment of strict predecessor sets
forces `a` to be first in its chain. If `b` is at position two
or later in another chain, then `b<a` requires the first two letters
of the two-chain projection to be in the chain of `b`. That
projection is uniform because every two-chain word has the same
number of extensions to a three-chain word. Consequently

```text
Pr(b<a) ≤ n(n−1) / [(2n)(2n−1)] < 1/3.
```

Eligibility therefore forces `b` to be a head as well. Every ordered
pair of distinct heads meets all the eligibility conditions. Chain
renaming allows us to fix `a=A_1` and `b=B_1`.

## A fibre with negative margin

Let `T` be any set of at most `k` auxiliary labels. Delete
`{a,b} ∪ T`, and prescribe the remaining order to list all retained
`A`s, then all retained `B`s, then all retained `C`s, each in
its chain order. This is a nonempty fibre. Let `p` count the deleted
`A` followers, and let `A_R` be the last retained `A`. Thus
`R≥n−p`. It precedes the first retained `B` in the chosen fibre,
so at most `k−p+1` letters `B` can precede `A_R`.

Partition the full words in this fibre by the counts of `B` and `C`
before `A_R`, and by the exact suffix after it. Fix such counts,
writing `j` for the number of `B`s. All arrangements before the cut
are shuffles of `R−1` letters `A`, `j` letters `B`, and the
fixed number of `C`s. Every two-letter word obtained by dropping
`C` has the same number of such shuffles. If `j=0`, all these
words have `a<b`. Otherwise the proportion with `b<a` is
`j/(R−1+j)`. The bounds

```text
R−1 ≥ n−p−1 ≥ 2k+2−p ≥ 2(k−p+1) ≥ 2j
```

give a proportion at most `1/3` in every part. The part with `j=0`
occurs, for instance in the full word consisting of complete chains in
the same `A,B,C` order. The full fibre therefore has
`Pr(b<a | fibre)<1/3`, or equivalently `2 BA−AB<0`.

This argument also applies to two chains by omitting `C`.
Reversing each chain gives an isomorphism from the dual to the same
family. Therefore a constant upper bound on auxiliary-set size cannot
give the fibrewise inequality for every width-three poset, even when
the choice of primal or dual and the eligible ordered pair may vary.

## Upper bounds within this family

For two chains put `q=ceil(n/2)` and delete the `q−1` followers
immediately after `b=B_1`. Fix an arbitrary fibre. Within it,
temporarily fix the order after deleting only the first `q` letters
of `B`, retaining `a` at one of its allowable positions. Let `m`
count the `A`s before the first retained `B` in this temporary word.
The deleted prefix of `B` is inserted by freely shuffling its `q`
letters with those `m` letters. If the first letter of the shuffle is
a `B`, then `b<a`. If `a` occurs after the first retained `B`,
all shuffles have `b<a`. Thus the conditional proportion of `b<a`
is at least `q/(m+q) ≥ q/(n+q) ≥ 1/3`. Averaging over the temporary
words gives the required nonnegative margin in each fibre. In
combination with the lower bound this proves the exact minimum for two
chains.

For three chains, delete all `n−1` followers of `b`. Within any
fibre, fix the temporary word consisting of the other two chains
including `a`. Its unrestricted shuffles with the whole `B` chain
start with `B` in exactly a third of the cases. This event implies
`b<a`, and averaging over temporary words gives a nonnegative margin.

## Replay

Run `python3 -B check-unbounded-auxiliary.py` in this directory.
The checker counts each tested obstructing fibre in two ways.
One count splits at the last retained `A` and `B` and uses
multinomial coefficients. The other exposes eligible chain heads
using a memoized state recursion. It also groups complete
linear extensions directly for small upper-bound cases.
The [receipt](unbounded-auxiliary.log) records the source hash and exact counts.

## Connected examples and pooling component orders

The obstruction also holds in connected posets. Adjoin a universal
bottom and a universal top, each in its own ordinal layer. This
preserves the width, adds the same predecessor to every middle
label, and leaves each middle branch unchanged because the top is
above both labels. All incomparable pairs are still in the middle
layer. Every full linear extension consists of the bottom, a
middle extension, and the top. Thus every middle fibre has the
same two counts with the same auxiliary set in the middle, even
if the auxiliary set additionally contains either new vertex.
Reversing the middle chains and exchanging the new vertices gives
self-duality. Connectivity follows from the universal bottom.

Pooling extensions by their orders *within* the parallel
components gives a different sufficient condition. Suppose a
width-at-most-three poset has an ordinal layer consisting of
parallel components, including a nonempty poset `A` of size `m`
and a chain `B` of length `ell`. Every label in the earlier
ordinal factor lies below the layer, and every label in the
later factor lies above it. Take `a` minimal in `A` and
`b` the head of `B`. Its branch is `B`, and the strict
predecessor sets of `a` and `b` are both the earlier factor.
Within a fibre that fixes the component orders and the orders
in the earlier and later factors, the shuffle of the component
orders is uniform. Its projection onto `A,B` is also a uniform
shuffle because the other components have a fixed number of
insertions for each such projection.

If `a` has internal rank `r` in its component's order, then
`a<b` happens exactly when the first `r` positions of that
two-component shuffle all come from `A`. Thus

```text
Pr(a<b | component orders) = C(m,r) / C(m+ell,r) ≤ m/(m+ell).
```

When `m ≤ 2 ell`, this yields `3 c(a,b) ≤ 2 t` in every
component-order fibre. The chain-branch theorem then supplies
a certified good pair for the whole poset. The argument uses
every component's internal order and pools their relative
interleavings. It applies to the obstruction family and allows
`A` to have width two.

The exact [replay](parallel-band.log) enumerates full linear
extensions of connected examples, a fork and a diamond against
a chain, a three-component layer, and a control outside the
size threshold. Run `python3 -B check-parallel-band.py`.
