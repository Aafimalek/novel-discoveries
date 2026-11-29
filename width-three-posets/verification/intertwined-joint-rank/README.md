# Exact rank envelope for intertwined rails

For the good-pair branch and low/high split of the [ordinal downset criterion](../ordinal-downset-credit/README.md), optimizing the joint rank margin over all valid rail interleavings cannot improve its two-head test. This covers arbitrary cross-relations between the rails in a block. The result concerns pointwise fixed-weight rank pooling with two fixed low anchors.

Fix a candidate low ideal D consisting of the preceding ordinal prefix and the two initial rail segments. Let x,y be the incomparable next heads, let C=|D|+1, and use the old gate increments A and B, where A bounds the additional rank of x and B that of y. For any two fixed low anchors u,v in D, write Gamma for their exact minimum joint rank from the downset formula. For nonnegative weights p,q the exact minimum margin over branch extensions is

    (p+q)(Gamma-C) - max(pA,qB).

For the lower bound, use the individual late-head bounds, the first-head bound C, and the anchor bound Gamma. For equality, choose an extension of D attaining Gamma. Such an extension exists because both anchors' downsets lie in D, where the downset construction can be applied. If x is first, append x, then all remaining vertices outside the inclusive upset of y, then y. The complement of that upset is an ideal that contains D and x, so the order can be extended inside it. The rank of y is the size of that complement plus one, which is exactly C+B by counting the two rail suffixes. The vertices of any later ordinal block are in the upset and leave the count unchanged. The rank of x is C. Swapping x and y attains the second extreme while using the same initial order of D. Therefore the rank extrema used by the separate bounds can occur simultaneously.

The best anchor pair can be taken among the at most two maxima of D, with repetition allowed, since increasing either anchor can only increase its rank. When Gamma<C neither test can pass; otherwise, setting s=Gamma-C, some fixed nonnegative weights with positive sum make the minimum margin nonnegative exactly when AB <= (A+B)s. The transposed weights (B,A) attain this condition. The necessity follows by multiplying pA <= (p+q)s and qB <= (p+q)s by B and A respectively, adding, and cancelling p+q.

The new Lean endpoint is the final natural-number criterion, WidthThree.Intertwined.gate_product_iff_weights. The rank-attainment statement is a written proof with independent finite replay for three examples. The replay compares a dynamic program over rail prefix sizes with full linear-extension enumeration, checking 1,116 margins. The original numerical pilot searched for a fixed-weight improvement and found none. The equality above explains the obstruction. For a stronger propagation criterion, a next method is to incorporate conditional comparison constraints, starting with the known [conditional XYZ diagnostic](../two-tails-and-late-barrier/README.md).

Run from this directory under Lean 4.36.0:

    sha256sum -c SHA256SUMS
    lean --version
    lean -j1 -M650 -DwarningAsError=true ExactWeightCriterion.lean
    python3 replay.py
    python3 ../two-tails-and-late-barrier/check_marginal.py

Lean's audited arithmetic theorem uses only propext and Quot.sound.
