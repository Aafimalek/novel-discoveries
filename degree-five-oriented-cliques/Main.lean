import Normal
import Cycle

open scoped BigOperators
open Finset Equiv
namespace DegreeFiveOClique
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma route_relabel {X : Type*} [Fintype X] (A : V → V → Bool) (B : X → X → Bool)
    (E : X ≃ V) (h : ∀ x y, B x y = A (E x) (E y)) (x y : X) :
    r B x y = r A (E x) (E y) := by
  simp only [r,a,h]
  congr 1
  exact Fintype.sum_equiv E _ _ (fun z => rfl)

theorem no_order18 (A : V → V → Bool) (h : Oclique A)
    (d : ∀ x, inD A x + outD A x ≤ 5) (hn : Fintype.card V = 18) : False := by
  classical
  obtain ⟨hr, hd⟩ := saturation A h d hn
  have ht (x : V) : t A x = 1 ∨ t A x = -1 := by
    rcases hd x with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [t,h,k]
  have hdo (x : N A) : outD A x.val = 2 := by
    rcases hd x.val with ⟨h,k⟩ | ⟨h,k⟩
    · exact False.elim (x.property (by simp [plus,t,h,k]))
    · exact k
  have hdi (x : P A) : inD A x.val = 2 := by
    rcases hd x.val with ⟨h,k⟩ | ⟨h,k⟩
    · exact h
    · have hh := x.property
      simp [plus,t,h,k] at hh
  have hv := internal_one A hr hd hn
  let S : Perm (P A) := bijOfUnique (plusOut A hv) (plusIn A hv)
  let Q : Perm (N A) := bijOfUnique (minusOut A ht hv) (minusIn A ht hv)
  let M : N A ≃ P A := bijOfUnique (crossOut A hdo ht hv) (crossIn A hdi ht hv)
  have hp (x y : P A) : y = S x ↔ A x.val y.val = true :=
    bijOfUnique_iff _ _ x y
  have hq (x y : N A) : y = Q x ↔ A x.val y.val = true :=
    bijOfUnique_iff _ _ x y
  have hm (x : N A) (y : P A) : y = M x ↔ A x.val y.val = true :=
    bijOfUnique_iff _ _ x y
  have hcp : Fintype.card (P A) = 9 := by
    have H := Fintype.card_congr (sumCompl (plus A))
    rw [Fintype.card_sum, hn] at H
    change Fintype.card (P A) + Fintype.card (N A) = 18 at H
    have H' : Fintype.card (N A) = Fintype.card (P A) := Fintype.card_congr M
    omega
  have hfree := short_free A S Subtype.val Subtype.val_injective h hr
    (fun x => (hp x (S x)).mp rfl)
  have hn0 : Nonempty (P A) := Fintype.card_pos_iff.mp (by omega)
  let x : P A := Classical.choice hn0
  have hs := orbit_size S hcp hfree x
  have hf : S x ≠ x := by simpa using hfree x 1 (by decide) (by decide)
  let L : Nine ≃ P A := orbitLabel S x hf hs hcp
  have hstep (i : Nine) : L (i+1) = S (L i) := orbitLabel_next S x hf hs hcp i
  let R : Nine ≃ N A := L.trans M.symm
  let T : Perm Nine := R.trans (Q.trans R.symm)
  let B : Nine → Nine → Bool := fun i j => A (L i).val (R j).val
  let E : D ≃ V := (sumCongr L R).trans (sumCompl (plus A))
  have EI (i : Nine) : E (.inl i) = (L i).val := rfl
  have EJ (i : Nine) : E (.inr i) = (R i).val := rfl
  have hsRel (i j : Nine) : C T B (.inl i) (.inl j) = A (L i).val (L j).val := by
    apply Bool.eq_iff_iff.mpr
    simp only [C, decide_eq_true_eq, ← hp, ← hstep, L.injective.eq_iff]
  have hqRel (i j : Nine) : C T B (.inr i) (.inr j) = A (R i).val (R j).val := by
    apply Bool.eq_iff_iff.mpr
    simp only [C, decide_eq_true_eq, ← hq, T, trans_apply, ← R.apply_eq_iff_eq, apply_symm_apply]
  have hmRel (i j : Nine) : C T B (.inr i) (.inl j) = A (R i).val (L j).val := by
    apply Bool.eq_iff_iff.mpr
    simp only [C, decide_eq_true_eq, ← hm, R, trans_apply, apply_symm_apply, L.injective.eq_iff]
  have H (i j : D) : C T B i j = A (E i) (E j) := by
    cases i <;> cases j
    · exact hsRel _ _
    · rfl
    · exact hmRel _ _
    · exact hqRel _ _
  have hRf (i j : D) : r (C T B) i j = req i j := by
    rw [route_relabel A (C T B) E H, hr, req, req]
    simp only [E.injective.eq_iff]
  have hTf (i : Nine) : T i ≠ i := by
    intro e
    have he : A (R i).val (R i).val = true := by
      rw [← hqRel]
      simp [C,e]
    rw [h.1] at he
    contradiction
  exact no_normal T B hRf hTf

theorem upper17 (A : V → V → Bool) (h : Oclique A)
    (d : ∀ x, inD A x + outD A x ≤ 5) : Fintype.card V ≤ 17 := by
  have h18 := upper18 A h d
  by_contra hn
  exact no_order18 A h d (by omega)

#print axioms upper17

end DegreeFiveOClique
