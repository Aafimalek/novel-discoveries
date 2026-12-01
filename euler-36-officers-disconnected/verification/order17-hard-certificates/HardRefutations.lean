import TwoGroupsConditional

/-!
# The eight hard refutations as one hypothesis

Size 17, minimum frequency two.  The geometry links reduce cases 3, 4 and 5 of the degree-two
split to "no Boolean model" statements about explicit clause lists.  Three case-3 lists are
refuted in the kernel (`TGLo*2Linked`).  For the other eight the kernel replay is too large, and
their unsatisfiability is checked by `cake_lpr` instead (see `README.md`).

`HardRefutations` collects the eight statements.  Each field is `Refuted F` for an explicit
list `F`.  `DumpHardCNF.lean` renders each `F` to DIMACS; the README records the SHA-256 of
those renderings and the `cake_lpr` runs on exactly those files.

This module proves the conditional exclusions of case 4 (`one_geometry_model`) and case 5
(`zero_geometry_model`).  `MinTwoHardConditional` joins them with case 3.
-/

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding
open LatinGap.PairEncoding.Families.TwoGroupsConditional (Refuted RefutedHard)

/-- Case 4: the corrected single-overlap formula `oneCNF` has no model. -/
def RefutedOne : Prop := Refuted oneCNF

/-- Case 5: the zero-overlap formula `zeroCNF` has no model. -/
def RefutedZero : Prop := Refuted zeroCNF

/-- The eight size-17 formulas whose refutation is checked by `cake_lpr`, not by the kernel. -/
structure HardRefutations : Prop where
  highSame : Refuted (highCNF .same)
  highCross1 : Refuted (highCNF .cross1)
  highCross2 : Refuted (highCNF .cross2)
  lowSame0 : Refuted (lowCNF .same .zero)
  lowCross10 : Refuted (lowCNF .cross1 .zero)
  lowCross20 : Refuted (lowCNF .cross2 .zero)
  one : RefutedOne
  zero : RefutedZero

/-- The six case-3 fields are `RefutedHard`. -/
theorem HardRefutations.refutedHard (h : HardRefutations) : RefutedHard :=
  ⟨h.highSame, h.highCross1, h.highCross2, h.lowSame0, h.lowCross10, h.lowCross20⟩

/-- **Single-overlap branch, conditional on `RefutedOne`.** -/
theorem no_design_single_overlap_of_refutation (refuted : RefutedOne) {D : Design 6}
    (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (h1 : NoTwoOnOneSide D) (h2 : NoTwoSides D)
    (hone : ∃ (p : PairKey 6) (k : Coord) (a : Fin 6), UnusedLow D p ∧ Overlap D p k a) :
    False :=
  refuted (one_geometry_model lin sat size min h1 h2 hone)

/-- **Zero-overlap branch, conditional on `RefutedZero`.** -/
theorem no_design_zero_overlap_of_refutation (refuted : RefutedZero) {D : Design 6}
    (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (hno : NoOverlap D)
    (hlow : ∃ p : PairKey 6, UnusedLow D p) : False :=
  refuted (zero_geometry_model lin sat size min hno hlow)

#print axioms HardRefutations.refutedHard
#print axioms no_design_single_overlap_of_refutation
#print axioms no_design_zero_overlap_of_refutation

end LatinGap.PairEncoding.Families
