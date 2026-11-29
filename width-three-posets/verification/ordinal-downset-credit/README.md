# Downset credit for ordinal two-rail blocks

**Written extension, with exact enumeration of a separating example. Not an end-to-end Lean proof.** This strengthens the sufficient [ordinal block criterion](../lean-ordinal-prefix-credit/ordinal-block-credit.md) by replacing rail-length lower bounds with the exact joint rank budget of two fixed low anchors. It does not settle arbitrary width-three posets.

## Exact two-anchor rank credit

Let D(u) be the inclusive downset of u in the branch S, and let ρ be a one-based rank in a linear extension of S. The smallest possible ρ(u)+ρ(v), including u=v, is

    |D(u)|+|D(v)|                               if u and v are comparable;
    min(|D(u)|,|D(v)|)+|D(u)∪D(v)|             otherwise.

For comparable anchors, place the smaller downset first and then extend to the larger downset, with each respective maximum last. Each anchor attains its downset size, the pointwise lower bound. This includes the repeated-anchor case. For incomparable anchors, the earlier rank is at least the corresponding downset size, while the later rank is at least the union size. For equality, place the downset of the anchor with the smaller inclusive downset first, ending at that anchor, and then extend to the union, ending at the other anchor. The latter ordering is possible because the first downset is an ideal and all the new vertices other than the second anchor strictly precede it. Extend to all of S. Thus this is exact over the set of all branch extensions, and in particular gives a valid bound on every actual restriction of an ambient extension.

## Stronger block criterion

Use the same good pair, exclusive branch and ordinal block hypotheses as the preceding work. Each block has two rails; the preceding ordinal prefix of size H≥2 has at most two maximal elements and has already been proved low when there is no balanced comparison. In such a ranking probability dichotomy, a label is low if Pr(a before label)<1/3 and high if the probability exceeds 2/3. By monotonicity in the poset the low set is an ideal of the branch.

For two candidate incomparable high heads x_i,y_j let D₀ be the preceding ordinal prefix and the two rail prefixes up to but not including the heads. It suffices to consider those (i,j) for which D₀ is an ideal, since all vertices in D₀, and no others in the current block, are low in this case. Choose a pair of labels u,v in D₀ (repetition allowed) whose exact credit Γ from the preceding formula is largest. The choice is fixed before considering any actual ranking. Use the old gate increments A,B, the positive distances to the first opposite-rail successor from the heads (or the rail end). Put C=H+i+j+1. The new sufficient requirement for each such pair is

    AB ≤ (A+B)(Γ−C).

The established head bounds are unchanged: the earlier head has rank ≤C and both heads have individual bounds C+A and C+B, respectively. Thus the transposed weights (B,A) give a pointwise weighted head sum ≤(A+B)C+AB, at most (A+B)(ρ(u)+ρ(v)). The previously checked fixed-weight rank pooling therefore contradicts both heads being high. This does not assume an independent law on restricted rankings.

The one-high, comparable-head, empty-rail and all-low cases retain their earlier proofs unchanged. In particular the same earlier low anchors can be used in those cases. The stronger criterion can replace the preceding scalar condition block by block, with the same start from a chain of length at least two and the same final cut. Whenever the earlier ordinal-prefix slack criterion succeeds, its fixed anchor lower bound is bounded by the maximum exact credit, so the new test is at least as strong on the same two-rail presentations.

## Checked separation

Take a two-vertex initial chain and a two-rail block of lengths six and six. In addition to the rail orders, add y₀<x₁, y₀<x₄, y₁<x₀ and y₁<x₁, then take transitive closure. The pair x₁,y₂ is incomparable and its associated low prefix is an ideal. For these heads A=4 and B=5. The old rail-count slack is 2 and 20>9·2. Yet the inclusive downset of x₀ includes both prefix vertices, y₀,y₁ and x₀. Repeating x₀ gives Γ=10; since C=6, the new slack is 4 and the gate product passes.

The replay exhausts all 210 linear extensions of this branch. It checks the exact joint credit formula on every anchor pair, and verifies the pointwise weighted inequality in every extension at all 24 compatible incomparable candidate head pairs. Exactly one compatible pair fails the old slack test. Adjoining an isolated a realizes this branch in a poset of width exactly three with the initial b a good-pair partner. This differentiates the two tests on the same presentation, not all possible width-three methods.

    sha256sum -c SHA256SUMS
    python3 replay.py
