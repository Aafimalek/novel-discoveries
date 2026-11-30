import SmallSemantics
import SmallMatching

/-!
# The refined matching clauses for minimum frequency one

For a normalized design of minimum frequency one (anchor word `(0,0,0,0)`),
`anchor_pair_bound` gives `f(i,0) + f(j,0) + 25 ≤ 2N` for distinct coordinates
`i, j ≠ 0`.  The clause `¬[f(i,0) ≥ a] ∨ ¬[f(j,0) ≥ b]` is therefore true whenever
`2N < a + b + 25`.  `okClauseM` accepts these clauses in addition to `okClause N 1`.
-/

namespace LatinGap.Small

open Finset

variable {D : Design 6}

/-- `[¬T(i,0,a), ¬T(j,0,b)]` with `i ≠ j` nonzero coordinates and `2N < a + b + 25`. -/
def chkMatch (N : ℕ) : List Sat.Literal → Bool
  | [.neg t1, .neg t2] =>
      decide (1512 ≤ t1) && decide (t1 < 1656) && decide (1512 ≤ t2) && decide (t2 < 1656) &&
        decide ((t1 - 1512) / 6 % 6 = 0) && decide ((t2 - 1512) / 6 % 6 = 0) &&
        decide (1 ≤ (t1 - 1512) / 36) && decide (1 ≤ (t2 - 1512) / 36) &&
        decide ((t1 - 1512) / 36 ≠ (t2 - 1512) / 36) &&
        decide (2 * N < ((t1 - 1512) % 6 + 1) + ((t2 - 1512) % 6 + 1) + 25)
  | _ => false

/-- A threshold variable, read off its index. -/
theorem val_thr_raw {t : ℕ} (h1 : 1512 ≤ t) (h2 : t < 1656) :
    val D t ↔ (t - 1512) % 6 + 1 ≤ freq D (f4 ((t - 1512) / 36), f6 ((t - 1512) / 6)) := by
  unfold val
  simp only [show ¬ t < 1296 by omega, show ¬ t < 1512 by omega, h2, ite_false, ite_true]

theorem f6_eq_zero {x : ℕ} (h : x % 6 = 0) : f6 x = 0 := Fin.ext (by simp [f6, h])

theorem f4_ne_zero {g : ℕ} (h1 : 1 ≤ g) (h2 : g < 4) : f4 g ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  rw [f4_val_lt g h2] at this
  simp at this
  omega

theorem chkMatch_sound {N : ℕ} (H : Hyp D N 1) {c : List Sat.Literal}
    (h : chkMatch N c = true) : (val D).satisfies c := by
  unfold chkMatch at h
  split at h
  · rename_i t1 t2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    by_cases hT : val D t1
    · apply lit_neg (i := t2) (by simp)
      intro hT2
      rw [val_thr_raw h1 h2] at hT
      rw [val_thr_raw h3 h4] at hT2
      rw [f6_eq_zero h5] at hT
      rw [f6_eq_zero h6] at hT2
      have n1 := f4_ne_zero h7 (show (t1 - 1512) / 36 < 4 by omega)
      have n2 := f4_ne_zero h8 (show (t2 - 1512) / 36 < 4 by omega)
      have n12 := f4_ne (i := (t1 - 1512) / 36) (j := (t2 - 1512) / 36) (by omega) (by omega) h9
      have hb := anchor_pair_bound H.linear H.saturated H.normal n1 n2 n12
      rw [H.card] at hb
      omega
    · exact lit_neg (i := t1) (by simp) hT
  · simp at h

/-- The checker of the minimum-one formulas with matching clauses. -/
def okClauseM (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClause N 1 c || chkMatch N c

theorem okClauseM_sound {N : ℕ} (H : Hyp D N 1) {c : List Sat.Literal}
    (h : okClauseM N c = true) : (val D).satisfies c := by
  simp only [okClauseM, Bool.or_eq_true] at h
  rcases h with h | h
  · exact okClause_sound H h
  · exact chkMatch_sound H h

/-- The link for minimum frequency one with matching clauses. -/
theorem no_design_of_refutation_match {N : ℕ} (f : Sat.Fmla) (hf : f.proof [])
    (hok : f.all (okClauseM N) = true) {D : Design 6} (hL : Linear D) (hS : Saturated D)
    (hC : D.card = N) (hmin : ∀ x, 1 ≤ freq D x) {x : Label 6} (hx : freq D x = 1) : False := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal hL hS hmin hx
  have H : Hyp D' N 1 := ⟨h1, h2, h3.trans hC, h4⟩
  exact hf (val D') ⟨fun c hc => okClauseM_sound H (List.all_eq_true.mp hok c hc)⟩

end LatinGap.Small

#print axioms LatinGap.Small.no_design_of_refutation_match
