import MinTwoRemaining
import Q2Linked

namespace LatinGap.Structure17
open LatinGap LatinGap.PairEncoding

/-- An unused low pair, oriented as a `PairKey` (inlined from
`EulerStructurePairKey`, whose import chain clashes with the shared base). -/
private theorem pairKey_of_unusedLowPair {D : Design 6} {x y : Label 6}
    (h : UnusedLowPair D x y) :
    ∃ p : PairKey 6, UnusedLow D p ∧
      ((p.i, p.a) = x ∧ (p.j, p.b) = y ∨ (p.i, p.a) = y ∧ (p.j, p.b) = x) := by
  rcases lt_or_gt_of_ne h.1 with hlt | hgt
  · exact ⟨⟨x.1, y.1, hlt, x.2, y.2⟩, ⟨h.2.2.2, h.2.1, h.2.2.1⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨y.1, x.1, hgt, y.2, x.2⟩, ⟨fun hu => h.2.2.2 (used_symm hu), h.2.2.1, h.2.1⟩,
      Or.inr ⟨rfl, rfl⟩⟩

/-- Case 2 of the split yields the archived `q2` hypothesis over `PairKey`. -/
theorem q2_of_twoNeighborsCase {D : Design 6} (h : TwoNeighborsCase D) :
    ∃ (p : PairKey 6) (k : Coord) (a b : Fin 6),
      UnusedLow D p ∧ a ≠ b ∧ Overlap D p k a ∧ Overlap D p k b := by
  obtain ⟨x, y, k, l, a, b, hu, -, -, -, -, -, hab, ha, hb, -⟩ := h
  obtain ⟨p, hp, hor⟩ := pairKey_of_unusedLowPair hu
  refine ⟨p, k, a, b, hp, hab, ?_, ?_⟩
  · rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · show Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)
      rw [e1, e2]; exact ha
    · show Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)
      rw [e1, e2]; exact ⟨ha.2, ha.1⟩
  · rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · show Used D (p.i, p.a) (k, b) ∧ Used D (p.j, p.b) (k, b)
      rw [e1, e2]; exact hb
    · show Used D (p.i, p.a) (k, b) ∧ Used D (p.j, p.b) (k, b)
      rw [e1, e2]; exact ⟨hb.2, hb.1⟩

/-- Case 2 is impossible at size 17. -/
theorem not_twoNeighborsCase {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) : ¬ TwoNeighborsCase D :=
  fun h => Families.Q2Linked.no_design_two_neighbors_one_group hD hS hc hm
    (q2_of_twoNeighborsCase h)

/-- At size 17 with minimum frequency two only cases 3–5 remain. -/
theorem minTwo_cases_after_q2 {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    TwoGroupsCase D ∨ SingleOverlapCase D ∨ ZeroOverlapCase D := by
  rcases minTwo_remaining_cases hD hS hc hm with h | h
  · exact absurd h (not_twoNeighborsCase hD hS hc hm)
  · exact h

#print axioms not_twoNeighborsCase
#print axioms minTwo_cases_after_q2

end LatinGap.Structure17
