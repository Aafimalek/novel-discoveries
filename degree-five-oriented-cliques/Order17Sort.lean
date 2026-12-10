import Order17Pins
import Order17Encoding
import Mathlib.Data.List.Sort

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

private theorem sortFin {n : Nat} (key : Fin n → Nat) :
    ∃ E : Equiv.Perm (Fin n), Monotone (key ∘ E) := by
  let le (i j : Fin n) := decide (key i ≤ key j)
  let vertices := (List.finRange n).mergeSort le
  have hlen : vertices.length = n := by simp [vertices]
  have hn : vertices.Nodup :=
    ((List.mergeSort_perm (List.finRange n) le).nodup_iff).mpr (List.nodup_finRange n)
  have hs : vertices.Sorted (fun i j => key i ≤ key j) := by
    unfold vertices
    simpa [List.Sorted, le] using (List.sorted_mergeSort (le := le)
      (fun a b c h₁ h₂ => by
        simp only [le, decide_eq_true_eq] at *
        exact h₁.trans h₂)
      (fun a b => by simp [le, le_total]) (List.finRange n))
  let atIndex (i : Fin n) := vertices.get (Fin.cast hlen.symm i)
  have hi : Function.Injective atIndex := by
    intro i j he
    have hc := hn.get_inj_iff.mp he
    exact (Fin.cast_injective hlen.symm) hc
  let E := Equiv.ofBijective atIndex ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨E, ?_⟩
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact hs.rel_get_of_lt hij
  · rfl

/-- The twelve exterior labels, in their original order. -/
def outsideLabel (i : Fin 12) : Fin 17 := ⟨i.val + 5, by omega⟩

def maskCode (B : Fin 17 → Fin 17 → Bool) (side : Nat) (v : Fin 17) : Nat :=
  ∑ bit : Fin 4, if continuationBit B side v bit then 2 ^ bit.val else 0

theorem maskCode_testBit (B : Fin 17 → Fin 17 → Bool) (side : Nat) (v : Fin 17)
    (bit : Fin 4) : (maskCode B side v).testBit bit.val = continuationBit B side v bit := by
  simp only [maskCode, Fin.sum_univ_four]
  fin_cases bit <;>
    cases h0 : continuationBit B side v 0 <;> cases h1 : continuationBit B side v 1 <;>
    cases h2 : continuationBit B side v 2 <;> cases h3 : continuationBit B side v 3 <;>
    simp [h0,h1,h2,h3] <;> decide

/-- The census only uses the fifteen nonempty continuation masks. -/
theorem maskCode_range (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) {side : Nat}
    (hs : side ≤ 4)
    (hp : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side))
    (hq : ∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4))
    {v : Fin 17} (hv : 5 ≤ v.val) :
    1 ≤ maskCode B side v ∧ maskCode B side v ≤ 15 := by
  obtain ⟨bit, hbit⟩ := anchorMask_nonempty B h hs hp hq hv
  have hne : maskCode B side v ≠ 0 := by
    intro hz
    have ht := maskCode_testBit B side v bit
    simp [hz, hbit] at ht
  refine ⟨by omega, ?_⟩
  have hsum : (∑ i : Fin 4, (2 : Nat) ^ i.val) = 15 := by decide
  rw [← hsum]
  exact sum_le_sum fun i _ => by split <;> simp

private def outsideEquiv : Fin 12 ≃ {v : Fin 17 // 5 ≤ v.val} where
  toFun i := ⟨outsideLabel i, by change 5 ≤ i.val + 5; omega⟩
  invFun v := ⟨v.val.val - 5, by have := v.property; have := v.val.isLt; omega⟩
  left_inv i := by apply Fin.ext; change i.val + 5 - 5 = i.val; omega
  right_inv v := by
    apply Subtype.ext
    apply Fin.ext
    change v.val.val - 5 + 5 = v.val.val
    have := v.property
    omega

private theorem sortOutside (key : Fin 17 → Nat) :
    ∃ E : Equiv.Perm (Fin 17), (∀ i, i.val < 5 → E i = i) ∧
      Monotone (fun i => key (E (outsideLabel i))) := by
  obtain ⟨P, hP⟩ := sortFin (key ∘ outsideLabel)
  let E := P.extendDomain outsideEquiv
  refine ⟨E, fun i hi => P.extendDomain_apply_not_subtype outsideEquiv (by omega), ?_⟩
  intro i j hij
  change key (P.extendDomain outsideEquiv (outsideEquiv i)) ≤
    key (P.extendDomain outsideEquiv (outsideEquiv j))
  rw [P.extendDomain_apply_image, P.extendDomain_apply_image]
  exact hP hij

/-- Exterior vertices can be sorted by mask and then by outdegree while
preserving the anchor pins and all labels within its neighborhood. -/
theorem order17_sortExterior (B : Fin 17 → Fin 17 → Bool) (side : Nat) :
    ∃ E : Equiv.Perm (Fin 17), (∀ i, i.val < 5 → E i = i) ∧
      let C := fun u v => B (E u) (E v)
      Monotone (fun i => 6 * maskCode C side (outsideLabel i) +
        (outD C (outsideLabel i)).toNat) := by
  obtain ⟨E, hE, hsorted⟩ := sortOutside (fun v => 6 * maskCode B side v + (outD B v).toNat)
  let C := fun u v => B (E u) (E v)
  have hmask (v : Fin 17) : maskCode C side v = maskCode B side (E v) := by
    unfold maskCode
    apply sum_congr rfl
    intro bit _
    have hb : E (anchorNeighbor bit) = anchorNeighbor bit := by
      apply hE
      change bit.val + 1 < 5
      omega
    simp [continuationBit, C, hb]
  refine ⟨E,hE,?_⟩
  change Monotone (fun i : Fin 12 =>
    6 * maskCode C side (outsideLabel i) + (outD C (outsideLabel i)).toNat)
  intro i j hij
  change 6 * maskCode C side (outsideLabel i) + (outD C (outsideLabel i)).toNat ≤
    6 * maskCode C side (outsideLabel j) + (outD C (outsideLabel j)).toNat
  rw [hmask, hmask, (degrees_relabel B E _).1, (degrees_relabel B E _).1]
  exact hsorted hij

theorem maskSort_constraints (B : Fin 17 → Fin 17 → Bool) (side : Nat)
    (hdegree : ∀ i : Fin 12, outD B (outsideLabel i) ≤ 5)
    (hsorted : Monotone (fun i => 6 * maskCode B side (outsideLabel i) +
      (outD B (outsideLabel i)).toNat)) :
    Monotone (fun i => maskCode B side (outsideLabel i)) ∧
    ∀ i j, i ≤ j → maskCode B side (outsideLabel i) = maskCode B side (outsideLabel j) →
      outD B (outsideLabel i) ≤ outD B (outsideLabel j) := by
  constructor
  · intro i j hij
    change maskCode B side (outsideLabel i) ≤ maskCode B side (outsideLabel j)
    have hm := hsorted hij
    have hi := hdegree i
    have hj := hdegree j
    dsimp at hm
    omega
  · intro i j hij he
    have hm := hsorted hij
    have hi := out_nonneg B (outsideLabel i)
    have hj := out_nonneg B (outsideLabel j)
    dsimp at hm
    omega

/-- Normalization for the anchor pins and exterior order used by the SAT
formulas. The exterior order compares masks first and outdegrees second. -/
theorem order17_sortedPinnedCases {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (side : Nat) (B : Fin 17 → Fin 17 → Bool), (side = 1 ∨ side = 2) ∧ Oclique B ∧
      (∀ v, v ≠ 0 → outD B v + inD B v = 5) ∧
      (∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side)) ∧
      (∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4)) ∧
      Monotone (fun i => 6 * maskCode B side (outsideLabel i) +
        (outD B (outsideLabel i)).toNat) := by
  obtain ⟨side, B, hside, hB, hdegree, hp, hq⟩ := order17_pinnedCases A h hn hd
  obtain ⟨E, hE, hsorted⟩ := order17_sortExterior B side
  have h0 : E 0 = 0 := hE 0 (by decide)
  have hs : side ≤ 4 := by omega
  have kept (v : Fin 17) (hv : 5 ≤ v.val) : 5 ≤ (E v).val := by
    by_contra! hh
    have he : E v = v := E.injective (hE (E v) hh)
    rw [he] at hh
    omega
  refine ⟨side, fun u v => B (E u) (E v), hside, oclique_relabel B E hB, ?_, ?_, ?_, hsorted⟩
  · intro v hv
    rw [(degrees_relabel B E v).1, (degrees_relabel B E v).2]
    exact hdegree (E v) fun he => hv (E.injective (he.trans h0.symm))
  · intro v
    change B (E 0) (E v) = _
    rw [h0, hp]
    by_cases hv : v.val < 5
    · rw [hE v hv]
    · have hleft : ¬ (E v).val ≤ side := by have := kept v (by omega); omega
      have hright : ¬ v.val ≤ side := by omega
      simp [hleft, hright]
  · intro v
    change B (E v) (E 0) = _
    rw [h0, hq]
    by_cases hv : v.val < 5
    · rw [hE v hv]
    · have hleft : ¬ (E v).val ≤ 4 := by have := kept v (by omega); omega
      have hright : ¬ v.val ≤ 4 := by omega
      simp [hleft, hright]

#print axioms order17_sortExterior
#print axioms maskCode_testBit
#print axioms maskCode_range
#print axioms maskSort_constraints
#print axioms order17_sortedPinnedCases

end DegreeFiveOClique
