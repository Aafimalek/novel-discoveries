import GlobalReduction

/-!
# The dual-closed global reduction

`GlobalCertificateReduction` fails at ten elements (computed; see
`Counterexample10.lean`), but in every failing case the order dual has a
certified good pair.  This file states the dual-closed version and proves that
it still implies the width-three 1/3–2/3 statement:

* `widthAtMostThree_dual`, `notChain_dual`: the dual of a width-three poset
  that is not a chain is again one;
* `rankingDualEquiv`: reversing ranks is a bijection between the linear
  extensions of `P` and of `Pᵒᵈ`;
* `natCard_ranking_dual`, `jointComparisonCount_dual`: hence `t` is the same
  and `c_{Pᵒᵈ}(x, y) = c_P(y, x)`;
* `hasBalancedPair_of_dual`: a balanced pair of `Pᵒᵈ` is a balanced pair of `P`;
* `DualCertificateReduction`: every width-three non-chain poset or its dual has
  a `CertifiedGoodPair`;
* `widthThreeConjecture_of_dualReduction`: `DualCertificateReduction` implies
  `WidthThreeConjecture`;
* `dualReduction_of_reduction`: it is implied by `GlobalCertificateReduction`.

`DualCertificateReduction` itself is **open**; it is checked by computation for
small posets only (`census-dual.py`).
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

section Dual

variable {P : Type*} [PartialOrder P]

theorem widthAtMostThree_dual (h : WidthAtMostThree P) : WidthAtMostThree Pᵒᵈ := by
  intro s anti
  have := h (s.map OrderDual.ofDual.toEmbedding) (by
    intro x hx y hy ne hle
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact anti hy' hx' (fun e => ne (congrArg OrderDual.ofDual e).symm)
      (OrderDual.ofDual_le_ofDual.mp hle))
  rwa [Finset.card_map] at this

theorem notChain_dual (h : NotChain P) : NotChain Pᵒᵈ := by
  obtain ⟨x, y, hxy, hyx⟩ := h
  exact ⟨OrderDual.toDual x, OrderDual.toDual y, fun h => hyx (OrderDual.toDual_le_toDual.mp h),
    fun h => hxy (OrderDual.toDual_le_toDual.mp h)⟩

variable {n : Nat}

/-- Reverse a ranking of `P` into a ranking of `Pᵒᵈ`. -/
def rankingToDual (R : Ranking P n) : Ranking Pᵒᵈ n where
  rank x := Fin.rev (R.rank (OrderDual.ofDual x))
  inj _ _ h := OrderDual.ofDual.injective (R.inj (Fin.rev_injective h))
  mono _ _ h := Fin.rev_lt_rev.mpr (R.mono (OrderDual.ofDual_lt_ofDual.mpr h))

/-- Reverse a ranking of `Pᵒᵈ` into a ranking of `P`. -/
def rankingOfDual (R : Ranking Pᵒᵈ n) : Ranking P n where
  rank x := Fin.rev (R.rank (OrderDual.toDual x))
  inj _ _ h := OrderDual.toDual.injective (R.inj (Fin.rev_injective h))
  mono _ _ h := Fin.rev_lt_rev.mpr (R.mono (OrderDual.toDual_lt_toDual.mpr h))

/-- Linear extensions of `P` and of its dual correspond by reversal. -/
def rankingDualEquiv : Ranking P n ≃ Ranking Pᵒᵈ n where
  toFun := rankingToDual
  invFun := rankingOfDual
  left_inv R := Ranking.eq_of_rank_eq fun x => by simp [rankingToDual, rankingOfDual]
  right_inv R := Ranking.eq_of_rank_eq fun x => by simp [rankingToDual, rankingOfDual]

theorem natCard_ranking_dual : Nat.card (Ranking Pᵒᵈ n) = Nat.card (Ranking P n) :=
  (Nat.card_congr rankingDualEquiv).symm

/-- `c_{Pᵒᵈ}(x, y) = c_P(y, x)`. -/
theorem jointComparisonCount_dual (x y : P) :
    jointComparisonCount (α := Pᵒᵈ) (n := n) (OrderDual.toDual x) (OrderDual.toDual y) =
      jointComparisonCount (α := P) (n := n) y x := by
  unfold jointComparisonCount
  exact (Nat.card_congr (rankingDualEquiv.subtypeEquiv fun R => by
    simp [rankingDualEquiv, rankingToDual, Fin.rev_lt_rev])).symm

theorem hasBalancedPair_of_dual [Fintype P] (h : HasBalancedPair Pᵒᵈ) : HasBalancedPair P := by
  obtain ⟨x, y, hxy, hyx, lo, hi⟩ := h
  have card : Fintype.card Pᵒᵈ = Fintype.card P := rfl
  rw [card, natCard_ranking_dual] at lo hi
  have jc := jointComparisonCount_dual (n := Fintype.card P) (OrderDual.ofDual x)
    (OrderDual.ofDual y)
  simp only [OrderDual.toDual_ofDual] at jc
  rw [jc] at lo hi
  exact ⟨OrderDual.ofDual y, OrderDual.ofDual x, fun h => hxy (OrderDual.ofDual_le_ofDual.mp h),
    fun h => hyx (OrderDual.ofDual_le_ofDual.mp h), lo, hi⟩

end Dual

/-- **The dual-closed global reduction** (open): every width-three poset that
is not a chain, or its order dual, has a certified good pair. -/
def DualCertificateReduction : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
    WidthAtMostThree P → NotChain P →
      (∃ a b : P, CertifiedGoodPair P a b) ∨ ∃ a b : Pᵒᵈ, CertifiedGoodPair Pᵒᵈ a b

theorem dualReduction_of_reduction (h : GlobalCertificateReduction) :
    DualCertificateReduction :=
  fun P _ _ _ width nc => Or.inl (h P width nc)

/-- **The dual-closed reduction implies the width-three statement.** -/
theorem widthThreeConjecture_of_dualReduction (h : DualCertificateReduction) :
    WidthThreeConjecture := by
  intro P _ _ width nc
  classical
  rcases h P width nc with ⟨a, b, hab⟩ | ⟨a, b, hab⟩
  · exact hasBalancedPair_of_certifiedGoodPair width hab
  · exact hasBalancedPair_of_dual
      (hasBalancedPair_of_certifiedGoodPair (widthAtMostThree_dual width) hab)

#print axioms widthAtMostThree_dual
#print axioms notChain_dual
#print axioms natCard_ranking_dual
#print axioms jointComparisonCount_dual
#print axioms hasBalancedPair_of_dual
#print axioms dualReduction_of_reduction
#print axioms widthThreeConjecture_of_dualReduction

end WidthThree.BlockPropagation
