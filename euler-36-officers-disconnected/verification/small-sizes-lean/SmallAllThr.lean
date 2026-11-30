import SmallMinHighs
import SmallCoordSort

/-!
# Frequency thresholds read in every other coordinate

By linearity the frequency of a label equals the number of its neighbours in **any**
other coordinate (`card_neighbors`).  `SmallSemantics` states the threshold truth tables
over one reference coordinate (`partner`); `chkThrAll` accepts the same truth-table rows
over every other coordinate (gen.py `--all-thr`).  The combined checkers `okClauseMHT`
(minimum two, `ValidM`) and `okClauseCT` (minimum one, `ValidC`) add these rows.
-/

namespace LatinGap.Small

open Finset

variable {D : Design 6}

/-- The literal of neighbour `b` (in coordinate `h`) in the threshold truth table. -/
def blockLitH (g h a b : ℕ) (bit : Bool) : Sat.Literal :=
  if bit then .neg (pv g h a b) else .pos (pv g h a b)

/-- One truth-table row over coordinate `h`. -/
def genThrH (g h a d mask : ℕ) : List Sat.Literal :=
  [blockLitH g h a 0 (mask.testBit 0), blockLitH g h a 1 (mask.testBit 1),
   blockLitH g h a 2 (mask.testBit 2), blockLitH g h a 3 (mask.testBit 3),
   blockLitH g h a 4 (mask.testBit 4), blockLitH g h a 5 (mask.testBit 5),
   if d ≤ pc6 mask then .pos (tIdx g a d) else .neg (tIdx g a d)]

def chkThrAll : List Sat.Literal → Bool
  | [l0, l1, l2, l3, l4, l5, l6] =>
      let t := litVar l6 - 1512
      decide (1512 ≤ litVar l6) && decide (litVar l6 < 1656) &&
        [0, 1, 2, 3].any fun h => decide (h ≠ t / 36) &&
          clEqb [l0, l1, l2, l3, l4, l5, l6]
            (genThrH (t / 36) h (t / 6 % 6) (t % 6 + 1) (maskOf l0 l1 l2 l3 l4 l5))
  | _ => false

theorem genThrH_sound (hL : Linear D) (g h a d mask : ℕ) (hg : g < 4) (hh : h < 4)
    (hgh : g ≠ h) (ha : a < 6) (hd1 : 1 ≤ d) (hd : d ≤ 6) :
    (val D).satisfies (genThrH g h a d mask) := by
  classical
  have hpv (b : ℕ) (hb : b < 6) : val D (pv g h a b) ↔ Used D (f4 g, f6 a) (f4 h, f6 b) :=
    val_pv _ _ _ _ hg hh hgh ha hb
  by_cases hall : ∀ b < 6, (Used D (f4 g, f6 a) (f4 h, f6 b) ↔ mask.testBit b)
  · have hfreq : freq D (f4 g, f6 a) = pc6 mask := by
      have hne : (f4 g, f6 a).1 ≠ f4 h := f4_ne hg hh hgh
      have hN : neighbors D (f4 g, f6 a) (f4 h) =
          univ.filter (fun b => Used D (f4 g, f6 a) (f4 h, b)) := by
        ext b; simp [mem_neighbors hne]
      rw [← card_neighbors hL hne, hN, card_filter, Fin.sum_univ_six]
      have h0 : Used D (f4 g, f6 a) (f4 h, 0) ↔ mask.testBit 0 = true := hall 0 (by norm_num)
      have h1 : Used D (f4 g, f6 a) (f4 h, 1) ↔ mask.testBit 1 = true := hall 1 (by norm_num)
      have h2 : Used D (f4 g, f6 a) (f4 h, 2) ↔ mask.testBit 2 = true := hall 2 (by norm_num)
      have h3 : Used D (f4 g, f6 a) (f4 h, 3) ↔ mask.testBit 3 = true := hall 3 (by norm_num)
      have h4 : Used D (f4 g, f6 a) (f4 h, 4) ↔ mask.testBit 4 = true := hall 4 (by norm_num)
      have h5 : Used D (f4 g, f6 a) (f4 h, 5) ↔ mask.testBit 5 = true := hall 5 (by norm_num)
      simp only [h0, h1, h2, h3, h4, h5, pc6]
    have hT := val_thr (D := D) g a d hg ha hd1 hd
    by_cases hdc : d ≤ pc6 mask
    · apply lit_pos (i := tIdx g a d) (by simp [genThrH, hdc])
      exact hT.mpr (hfreq ▸ hdc)
    · apply lit_neg (i := tIdx g a d) (by simp [genThrH, hdc])
      intro h'; exact hdc (hfreq ▸ hT.mp h')
  · push Not at hall
    obtain ⟨b, hb, hmis⟩ := hall
    have hmem : blockLitH g h a b (mask.testBit b) ∈ genThrH g h a d mask := by
      interval_cases b <;> simp [genThrH]
    refine satisfies_of_mem hmem ?_
    unfold blockLitH LitTrue
    cases hbit : mask.testBit b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpv b hb]
      rw [hbit] at hmis
      tauto
    · simp only [↓reduceIte]
      rw [hpv b hb]
      rw [hbit] at hmis
      tauto

theorem chkThrAll_sound (hL : Linear D) {c : List Sat.Literal} (h : chkThrAll c = true) :
    (val D).satisfies c := by
  unfold chkThrAll at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨h1, h2⟩, hh, hmem, hne, he⟩ := h
    rw [clEqb_eq he]
    have hh4 : hh < 4 := by simp at hmem; omega
    exact genThrH_sound hL _ _ _ _ _ (by omega) hh4 (Ne.symm hne) (by omega) (by omega)
      (by omega)
  · simp at h

/-- Minimum two: min-highs checker plus thresholds in every coordinate. -/
def okClauseMHT (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClauseMH N c || chkThrAll c

theorem valid_okClauseMHT {N : ℕ} (c : List Sat.Literal) (h : okClauseMHT N c = true) :
    ValidM N c := by
  simp only [okClauseMHT, Bool.or_eq_true] at h
  rcases h with h | h
  · exact valid_okClauseMH c h
  · exact fun D H _ _ => chkThrAll_sound H.linear h

/-- Minimum one: coordinate-sorted checker plus thresholds in every coordinate. -/
def okClauseCT (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClauseC N c || chkThrAll c

theorem valid_okClauseCT {N : ℕ} (c : List Sat.Literal) (h : okClauseCT N c = true) :
    ValidC N c := by
  simp only [okClauseCT, Bool.or_eq_true] at h
  rcases h with h | h
  · exact valid_okClauseC c h
  · exact fun D H _ => chkThrAll_sound H.linear h

end LatinGap.Small

#print axioms LatinGap.Small.valid_okClauseMHT
#print axioms LatinGap.Small.valid_okClauseCT
