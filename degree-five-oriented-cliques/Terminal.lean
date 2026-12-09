import Mathlib.Tactic

namespace DegreeFiveOClique

abbrev Nine := Fin 9

def wide (i j : Nine) : Prop :=
  j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2

def narrow (i j : Nine) : Prop := j = i + 1 ∨ j = i - 1

instance (i j : Nine) : Decidable (wide i j) := by unfold wide; infer_instance
instance (i j : Nine) : Decidable (narrow i j) := by unfold narrow; infer_instance

def widePerm (S : Equiv.Perm Nine) (i j : Nine) : Prop :=
  j = S i ∨ i = S j ∨ j = S (S i) ∨ i = S (S j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem common_neighbors :
    ∀ i j x y : Nine, wide i j ∧ wide i x ∧ wide j x ∧ wide i y ∧ wide j y →
    x = y ∨ narrow i j := by decide

def b (B : Nine → Nine → Bool) (i j : Nine) : ℤ := if B i j then 1 else 0

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

lemma b_nonneg (B : Nine → Nine → Bool) (i j : Nine) : 0 ≤ b B i j := by
  unfold b; split <;> omega

theorem terminal_impossible (T : Equiv.Perm Nine) (B : Nine → Nine → Bool)

    (nocycle3 : ∀ i, T (T (T i)) ≠ i)
    (square : ∀ i j, widePerm T i j ↔ wide i j)
    (same : ∀ i j, i ≠ j →
      b B i j + b B j i = (if wide i j then 0 else 1))
    (cross : ∀ i j, bit (i = j) + b B i j + b B (i + 1) j +
      b B i (T.symm j) + bit (T j = i) + bit (j + 1 = i) = 1) : False := by
  have close (i : Nine) : narrow i (T i) := by
    have h1 : wide i (T i) := (square i _).mp (Or.inl rfl)
    have h2 : wide i (T.symm i) := (square i _).mp
      (Or.inr (Or.inl (T.apply_symm_apply i).symm))
    have h3 : wide (T i) (T.symm i) := (square _ _).mp
      (Or.inr (Or.inr (Or.inr (by simp))))
    have h4 : wide i (T (T i)) := (square i _).mp (Or.inr (Or.inr (Or.inl rfl)))
    have h5 : wide (T i) (T (T i)) := (square _ _).mp (Or.inl rfl)
    rcases common_neighbors i (T i) (T.symm i) (T (T i)) ⟨h1,h2,h3,h4,h5⟩ with e | h
    · exact False.elim (nocycle3 i (by rw [← e, T.apply_symm_apply]))
    · exact h
  have backward (i : Nine) : T i = i - 1 := by
    rcases close i with h | h
    · have H := cross (i+1) i
      rw [h] at H
      -- The two final indicators are both one.
      have hh : bit (i + 1 = i + 1) = 1 := by simp [bit]
      have ha := b_nonneg B (i+1) i
      have hb := b_nonneg B (i+1+1) i
      have hc := b_nonneg B (i+1) (T.symm i)
      have hd : 0 ≤ bit (i+1=i) := by unfold bit; split <;> omega
      omega
    · exact h
  have bs (i : Nine) : T.symm i = i + 1 := by
    apply T.injective
    rw [T.apply_symm_apply, backward]
    revert i
    decide
  have bnear (i j : Nine) (h : i ≠ j) (hh : wide i j) : b B i j = 0 := by
    have H := same i j h
    rw [if_pos hh] at H
    have := b_nonneg B i j
    have := b_nonneg B j i
    omega
  -- Evaluate the only possible lengths once, at three pairs of concrete indices.
  have h02 := cross 0 2
  have h21 := cross 2 0
  have h03 := same 0 3 (by decide)
  simp only [backward, bs] at h02 h21
  have b02 := bnear 0 2 (by decide) (by decide)
  have b12 := bnear 1 2 (by decide) (by decide)
  have b20 := bnear 2 0 (by decide) (by decide)
  have b21 := bnear 2 1 (by decide) (by decide)
  change 0 + b B 0 2 + b B 1 2 + b B 0 3 + 0 + 0 = 1 at h02
  change 0 + b B 2 0 + b B 3 0 + b B 2 1 + 0 + 0 = 1 at h21
  rw [b02,b12] at h02
  rw [b20,b21] at h21
  have nw : ¬ wide (0 : Nine) 3 := by decide
  rw [if_neg nw] at h03
  omega

end DegreeFiveOClique
