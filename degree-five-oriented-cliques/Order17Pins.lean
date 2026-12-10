import Order17Sources

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

private def graphClass (B : Fin 17 → Fin 17 → Bool) (x : Fin 17) : Fin 4 :=
  if x = 0 then 0 else if B 0 x then 1 else if B x 0 then 2 else 3

private def labelClass (side : Nat) (x : Fin 17) : Fin 4 :=
  if x = 0 then 0 else if x.val ≤ side then 1 else if x.val ≤ 4 then 2 else 3

private theorem graphClass_zero (B : Fin 17 → Fin 17 → Bool) (x : Fin 17) :
    graphClass B x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [graphClass, hx]
  · cases h₁ : B 0 x <;> cases h₂ : B x 0 <;> simp [graphClass, hx, h₁, h₂]

private theorem graphClass_out (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) (x : Fin 17) :
    graphClass B x = 1 ↔ B 0 x = true := by
  by_cases hx : x = 0
  · subst x
    simp [graphClass, h.1]
  · cases h₁ : B 0 x <;> cases h₂ : B x 0 <;> simp [graphClass, hx, h₁, h₂]

private theorem graphClass_in (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) (x : Fin 17) :
    graphClass B x = 2 ↔ B x 0 = true := by
  by_cases hx : x = 0
  · subst x
    simp [graphClass, h.1]
  · cases h₁ : B 0 x
    · cases h₂ : B x 0 <;> simp [graphClass, hx, h₁, h₂]
    · simp [graphClass, hx, h₁, h.2.1 0 x h₁]

private theorem labelClass_out (side : Nat) (x : Fin 17) :
    labelClass side x = 1 ↔ 0 < x.val ∧ x.val ≤ side := by
  by_cases hx : x = 0
  · subst x
    simp [labelClass]
  · have hp : 0 < x.val := Nat.pos_of_ne_zero fun hz => hx (Fin.ext hz)
    by_cases h : x.val ≤ side
    · simp [labelClass, hx, hp, h]
    · by_cases h' : x.val ≤ 4 <;> simp [labelClass, hx, h, h']

private theorem labelClass_in {side : Nat} (x : Fin 17) :
    labelClass side x = 2 ↔ side < x.val ∧ x.val ≤ 4 := by
  by_cases hx : x = 0
  · subst x
    simp [labelClass]
  · by_cases h₁ : x.val ≤ side
    · simp [labelClass, hx, h₁, Nat.not_lt.mpr h₁]
    · by_cases h₂ : x.val ≤ 4 <;> simp [labelClass, hx, h₁, h₂, Nat.lt_of_not_ge h₁]

private theorem card_bool (f : Fin 17 → Bool) :
    (Fintype.card {x : Fin 17 // f x = true} : ℤ) =
      ∑ x, (if f x then 1 else 0) := by
  rw [Fintype.card_subtype]
  simp [← sum_filter]

private theorem card_classes (f : Fin 17 → Fin 4) :
    (∑ k, Fintype.card {x : Fin 17 // f x = k}) = 17 := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
  simp

/-- The four neighbors of the anchor can be put at labels 1–4, with the
anchor outneighbors occupying the first block. -/
theorem order17_pinAnchor (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    {side : Nat} (hs : side = 1 ∨ side = 2)
    (ho : outD B 0 = side) (hdeg : outD B 0 + inD B 0 = 4) :
    ∃ E : Equiv.Perm (Fin 17), E 0 = 0 ∧
      (∀ x, B 0 (E x) = decide (0 < x.val ∧ x.val ≤ side)) ∧
      (∀ x, B (E x) 0 = decide (side < x.val ∧ x.val ≤ 4)) := by
  classical
  let source := labelClass side
  let target := graphClass B
  have s0 : Fintype.card {x : Fin 17 // source x = 0} = 1 := by
    rcases hs with rfl | rfl <;> decide
  have s1 : Fintype.card {x : Fin 17 // source x = 1} = side := by
    rcases hs with rfl | rfl <;> decide
  have s2 : Fintype.card {x : Fin 17 // source x = 2} = 4 - side := by
    rcases hs with rfl | rfl <;> decide
  have t0 : Fintype.card {x : Fin 17 // target x = 0} = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (graphClass_zero B))]
    exact Fintype.card_subtype_eq 0
  have t1 : Fintype.card {x : Fin 17 // target x = 1} = side := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (graphClass_out B h))]
    exact_mod_cast (card_bool (B 0)).trans ho
  have t2 : Fintype.card {x : Fin 17 // target x = 2} = 4 - side := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (graphClass_in B h))]
    have hi := card_bool (fun x => B x 0)
    change _ = inD B 0 at hi
    omega
  have t3 : Fintype.card {x : Fin 17 // target x = 3} =
      Fintype.card {x : Fin 17 // source x = 3} := by
    have hS := card_classes source
    have hT := card_classes target
    simp only [Fin.sum_univ_four, s0, s1, s2] at hS
    simp only [Fin.sum_univ_four, t0, t1, t2] at hT
    omega
  have hc (k : Fin 4) :
      Fintype.card {x : Fin 17 // source x = k} =
        Fintype.card {x : Fin 17 // target x = k} := by
    fin_cases k
    · exact s0.trans t0.symm
    · exact s1.trans t1.symm
    · exact s2.trans t2.symm
    · exact t3.symm
  let F (k : Fin 4) := Fintype.equivOfCardEq (hc k)
  let E := Equiv.ofFiberEquiv F
  have hE (x : Fin 17) : target (E x) = source x := Equiv.ofFiberEquiv_map F x
  refine ⟨E, ?_, ?_, ?_⟩
  · apply (graphClass_zero B (E 0)).mp
    change target (E 0) = 0
    simp [hE, source, labelClass]
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← graphClass_out B h, show graphClass B (E x) = labelClass side x from hE x]
    exact labelClass_out side x
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← graphClass_in B h, show graphClass B (E x) = labelClass side x from hE x]
    exact labelClass_in x

/-- Any counterexample has a labelling that satisfies the raw anchor pin
constraints for one of the two possible sides. -/
theorem order17_pinnedCases {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (side : Nat) (B : Fin 17 → Fin 17 → Bool), (side = 1 ∨ side = 2) ∧ Oclique B ∧
      (∀ v, v ≠ 0 → outD B v + inD B v = 5) ∧
      (∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side)) ∧
      (∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4)) := by
  obtain ⟨B, hB, hz, hout, hdeg⟩ := order17_anchorCases A h hn hd
  let side := (outD B 0).toNat
  have hs : side = 1 ∨ side = 2 := by rcases hout with ho | ho <;> simp [side, ho]
  have ho : outD B 0 = side := by rcases hout with ho | ho <;> simp [side, ho]
  obtain ⟨E, hE, hp, hn⟩ := order17_pinAnchor B hB hs ho hz
  refine ⟨side, fun u v => B (E u) (E v), hs, oclique_relabel B E hB, ?_, ?_, ?_⟩
  · intro v hv
    rw [(degrees_relabel B E v).1, (degrees_relabel B E v).2]
    exact hdeg (E v) fun he => hv (E.injective (he.trans hE.symm))
  · intro x
    change B (E 0) (E x) = _
    rw [hE, hp]
  · intro x
    change B (E x) (E 0) = _
    rw [hE, hn]

#print axioms order17_pinAnchor
#print axioms order17_pinnedCases

end DegreeFiveOClique
