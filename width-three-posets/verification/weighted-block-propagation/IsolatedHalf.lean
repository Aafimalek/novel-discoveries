import CutPropagation

/-!
# The good-pair inequality for an isolated label

If `a` is comparable to nothing and `b` is minimal, swapping the ranks of `a`
and `b` injects the rankings with `a` before `b` into those with `b` before
`a`. Hence `2 * c b ≤ t`, which is the hypothesis `half` of
`exists_balanced_of_cut_certificates`.
-/

namespace WidthThree.BlockPropagation

open WidthThree

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] {n : Nat}

private theorem card_add_card_le {γ : Type*} [Finite γ] (E F : γ → Prop)
    (disj : ∀ r, E r → ¬ F r) :
    Nat.card {r // E r} + Nat.card {r // F r} ≤ Nat.card γ := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun r _ hE => disj r hE)]
  exact Finset.card_le_univ _

theorem half_of_isolated {a b : P} (hab : a ≠ b)
    (isolated : ∀ z, ¬ a < z ∧ ¬ z < a) (minimal : ∀ z, ¬ z < b) :
    2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n) := by
  classical
  let swapped (R : Ranking P n) (h : R.rank a < R.rank b) : Ranking P n :=
    ⟨fun z => R.rank (Equiv.swap a b z), R.inj.comp (Equiv.swap a b).injective, by
      intro u v huv
      have ua : u ≠ a := fun e => (isolated v).1 (e ▸ huv)
      have va : v ≠ a := fun e => (isolated u).2 (e ▸ huv)
      have vb : v ≠ b := fun e => minimal u (e ▸ huv)
      have sv : Equiv.swap a b v = v := Equiv.swap_apply_of_ne_of_ne va vb
      simp only [sv]
      by_cases ub : u = b
      · subst ub
        rw [Equiv.swap_apply_right]
        exact h.trans (R.mono huv)
      · rw [Equiv.swap_apply_of_ne_of_ne ua ub]
        exact R.mono huv⟩
  have swapLe : jointComparisonCount (n := n) a b ≤
      Nat.card {R : Ranking P n // R.rank b < R.rank a} := by
    apply Nat.card_le_card_of_injective
      (fun R : {R : Ranking P n // R.rank a < R.rank b} =>
        (⟨swapped R.val R.property, by
          change R.val.rank (Equiv.swap a b b) < R.val.rank (Equiv.swap a b a)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact R.property⟩ : {R : Ranking P n // R.rank b < R.rank a}))
    intro R T e
    have ranks := congrArg (fun s => s.1.rank) e
    apply Subtype.ext
    apply Ranking.eq_of_rank_eq
    intro z
    have := congrFun ranks (Equiv.swap a b z)
    simpa only [swapped, Equiv.swap_apply_self] using this
  have total := card_add_card_le (fun R : Ranking P n => R.rank a < R.rank b)
    (fun R : Ranking P n => R.rank b < R.rank a) (fun _ h h' => lt_asymm h h')
  change jointComparisonCount (n := n) a b + _ ≤ _ at total
  omega

#print axioms half_of_isolated

end
end WidthThree.BlockPropagation
