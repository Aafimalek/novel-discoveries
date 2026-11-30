import ZeroGeometry

/-!
# Zero-overlap family: conditional exclusion

`zero_geometry_model` reduces every design of branch 5 (some unused pair of
degree-two labels, no unused degree-two pair with a common used neighbor) to a
Boolean model of the exact clause list `zeroCNF` (`min2_f17.py zero`,
SHA-256 `13b12a92…86fc`).  The kernel refutation of `zeroCNF` is not yet
available (its archived DRAT proof is 294 MB, 166 million resolution steps),
so the exclusion is stated with the refutation as an explicit hypothesis.
-/

namespace LatinGap.PairEncoding.Families.ZeroConditional
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

theorem no_design_zero_overlap_of_refutation
    (refuted : ¬ ∃ v : ℕ → Bool, ∀ c ∈ zeroCNF, NumberedHolds v c)
    {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (hno : NoOverlap D)
    (hlow : ∃ p : PairKey 6, UnusedLow D p) : False :=
  refuted (zero_geometry_model lin sat size min hno hlow)

#print axioms no_design_zero_overlap_of_refutation

end LatinGap.PairEncoding.Families.ZeroConditional
