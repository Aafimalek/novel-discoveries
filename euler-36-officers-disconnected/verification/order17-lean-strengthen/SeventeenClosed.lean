import SeventeenAfterDegreeOne
import StrengthenClosed

/-!
# Size 17 is impossible

`Structure17.seventeen_cases_after_degree_one` (degree-one exclusion, cases 1 and 2 closed)
leaves the two-groups, single-overlap and zero-overlap cases; `StrengthenClosed` excludes
each of them.  The bridges below restate the case predicates of `EulerMinTwoCaseSplit`
(`UnusedLowPair`, `CommonNbr` on labels) in the `PairKey` form of the geometry theorems.
-/

namespace LatinGap.Strengthen17
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families LatinGap.Structure17
open LatinGap.PairEncoding.Strengthen

variable {D : Design 6}

/-- The ordered pair key of the labels `x`, `y` in different groups. -/
theorem pairKey_of_unusedLowPair {x y : Label 6} (h : UnusedLowPair D x y) :
    ∃ p : PairKey 6, UnusedLow D p ∧ ∀ g c, CommonNbr D x y g c → Overlap D p g c := by
  obtain ⟨ne, fx, fy, hu⟩ := h
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨⟨x.1, y.1, lt, x.2, y.2⟩, ⟨hu, fx, fy⟩, fun g c hc => hc⟩
  · exact ⟨⟨y.1, x.1, gt, y.2, x.2⟩, ⟨fun hU => hu (used_symm hU), fy, fx⟩,
      fun g c hc => ⟨hc.2, hc.1⟩⟩

/-- The labels of a pair key form an unused low pair. -/
theorem unusedLowPair_of_pairKey {p : PairKey 6} (h : UnusedLow D p) :
    UnusedLowPair D (p.i, p.a) (p.j, p.b) :=
  ⟨ne_of_lt p.increasing, h.2.1, h.2.2, h.1⟩

theorem not_twoGroupsCase (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) : ¬ TwoGroupsCase D := by
  rintro ⟨hno, x, y, k, l, a, b, hp, xk, xl, yk, yl, kl, ha, hb, -, -, hprof⟩
  have ov : SymNoTwo D := fun x' y' g c d hxy hu hx hy cd u1 v1 u2 v2 =>
    hno ⟨x', y', g, c, d, ⟨hxy, hx, hy, hu⟩, cd, ⟨u1, v1⟩, ⟨u2, v2⟩⟩
  obtain ⟨hxy, fx, fy, hu⟩ := hp
  have prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l := by
    rcases hprof with h | ⟨g, hg, h3⟩ | ⟨-, g, gx, gy, h3⟩
    · exact Or.inl fun g => noThreeLow_of_card (h g)
    · rcases hg with rfl | rfl
      · exact Or.inr (Or.inl (noFourHigh_of_card h3))
      · exact Or.inr (Or.inr (Or.inl (noFourHigh_of_card h3)))
    · have key : ∀ p q r s t : Coord, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
          t ≠ p → t ≠ q → t = r ∨ t = s := by decide +kernel
      rcases key x.1 y.1 k l g hxy xk xl yk yl kl gx gy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl (noFourHigh_of_card h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (noFourHigh_of_card h3))))
  exact no_design_two_groups hD hS hc hm ov x y k l a b hxy hu fx fy kl xk xl yk yl ha hb prof

theorem not_singleOverlapCase (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) : ¬ SingleOverlapCase D := by
  rintro ⟨hn1, hn2, x, y, k, a, hp, hcn, -⟩
  have h1 : NoTwoOnOneSide D := fun p g c d low cd o1 o2 =>
    hn1 ⟨(p.i, p.a), (p.j, p.b), g, c, d, unusedLowPair_of_pairKey low, cd, o1, o2⟩
  have h2 : NoTwoSides D := fun p g g' c d low gg o1 o2 =>
    hn2 ⟨(p.i, p.a), (p.j, p.b), g, g', c, d, unusedLowPair_of_pairKey low, gg, o1, o2⟩
  obtain ⟨p, low, ov⟩ := pairKey_of_unusedLowPair hp
  exact no_design_single_overlap hD hS hc hm h1 h2 ⟨p, k, a, low, ov k a hcn⟩

theorem not_zeroOverlapCase (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) : ¬ ZeroOverlapCase D := by
  rintro ⟨⟨x, y, hp⟩, hnone⟩
  have hno : NoOverlap D := fun p g c low o =>
    hnone _ _ (unusedLowPair_of_pairKey low) g c o
  obtain ⟨p, low, -⟩ := pairKey_of_unusedLowPair hp
  exact no_design_zero_overlap hD hS hc hm hno ⟨p, low⟩

/-- **No linear saturated design of order six has 17 words.** -/
theorem card_ne_17 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 17 := by
  intro D hD hS hc
  have hm := seventeen_min_two hD hS hc
  rcases seventeen_cases_after_degree_one hD hS hc with h | h | h
  · exact not_twoGroupsCase hD hS hc hm h
  · exact not_singleOverlapCase hD hS hc hm h
  · exact not_zeroOverlapCase hD hS hc hm h

#print axioms pairKey_of_unusedLowPair
#print axioms not_twoGroupsCase
#print axioms not_singleOverlapCase
#print axioms not_zeroOverlapCase
#print axioms card_ne_17

end LatinGap.Strengthen17
