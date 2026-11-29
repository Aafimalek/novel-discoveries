# The full quadrangle-support complex of the order-three Singer flag

**Written finite-geometric characterization plus exact replay; not Lean-verified.** This extends the [singleton coexistence result](../singer-flag-singleton-profile/README.md) to arbitrary sets of the 24 active variables. It is a circuit-search restriction, not a lower bound on gates or an upstream submission.

For the canonical flag erase point 0 and line 0, as in the existing normalization. For a quadrangle Q (four points with no three collinear), let H_Q be its reduced support, consisting of its retained points and the retained lines disjoint from it. For a set T of active variables write P for its point subset and J for its line subset.

**Characterization.** The inclusion T⊆H_Q holds for some Q if and only if all of the following hold:

1. P has at most four points and has no collinear triple.
2. J has at most three lines and has no concurrent triple.
3. No point of P is incident to a line of J.

To prove necessity, a quadrangle meets 4·4−6=10 distinct lines: each point has four lines, and the six pair lines are distinct with no triple overlap. Its three disjoint lines cannot be concurrent, since otherwise Q would be contained in the remaining one line of that pencil. Erasure cannot introduce a violation.

For sufficiency first extend J, in the full 13-line plane, to three nonconcurrent lines disjoint from P. If J already has three, use it. If |P|=4, take the three disjoint lines of the quadrangle P. If |P|=3, then the three noncollinear points meet 3·4−3=9 lines, leaving four choices. No three of those choices can be concurrent: a remaining pencil line would then contain all three points. If |P|≤2, at least six lines are disjoint from P. Extend J to two such lines first. At most four lines pass through the intersection of those two, so a third disjoint line not through that intersection exists.

The three nonconcurrent lines have union of size 3·4−3=9, so their complement Q consists of exactly four points and contains P. Any other line meets their union in at least two points (one point common to all three would be concurrence); consequently it contains at most two points of Q. Thus Q is a quadrangle. The completion in the full plane is valid even if it uses an erased element, since T contains no erased element.

In fact the point bound follows from no collinear triple: five points without a collinear triple would meet exactly 5·4−10=10 lines, leaving three disjoint lines. Those three cannot be concurrent, but nonconcurrent lines leave only four points outside them. Thus the entire support complex is determined by incident point-line pairs, collinear point triples, concurrent line triples and four-line sets. This is useful even for two outputs whose singleton profiles are both empty.

## Application and exact check

For monotone outputs with disjoint quadrangle hits, any accepted support U of one and any accepted support V of the other must have U∪V violate the characterization. Otherwise a common Q would make both outputs hit. Conversely, if this condition holds for all inclusion-minimal accepted supports contained in the complex, the two hit families are disjoint. The test therefore avoids checking all 234 quadrangles for each proposed cross pair of supports. It says nothing about the number of gates required to realize such profiles.

The replay checks the Singer plane incidences, enumerates the 234 quadrangles and all 237,406 active point/line profiles in the two size caps, and compares the characterization with the exact subset enumeration. There are 6,754 extendable profiles including the empty set. It also checks the constructive completion using triples of disjoint lines for every accepted profile. No circuit solver or Lean was used. The assigned 56-gate theorem remains open.

    sha256sum -c SHA256SUMS
    python3 replay.py
