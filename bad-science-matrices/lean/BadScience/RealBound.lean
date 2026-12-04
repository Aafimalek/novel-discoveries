import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import BadScience.Finite

namespace BadScience
open Finset

def coords (x : Oct) : Fin 8 → ℤ := ![x.a,x.b,x.c,x.d,x.e,x.f,x.g,x.h]
noncomputable def score (w : Fin 8 → ℝ) (x : Oct) : ℝ := ∑ i, w i * (coords x i : ℝ)
noncomputable def threshold : ℝ := 2 * Real.sqrt 3 - 2
noncomputable def intercept : ℝ := 32 * (2 - Real.sqrt 3)
noncomputable def line (m : ℕ) : ℝ := threshold * m + intercept

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_lo : (17:ℝ)/10 < Real.sqrt 3 := by
  nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
lemma sqrt3_hi : Real.sqrt 3 < 2 := by
  nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
lemma threshold_pos : 0 < threshold := by unfold threshold; linarith [sqrt3_lo]
lemma intercept_pos : 0 < intercept := by unfold intercept; linarith [sqrt3_hi]
lemma line_pos (m : ℕ) : 0 < line m := by
  unfold line
  exact add_pos_of_nonneg_of_pos (mul_nonneg threshold_pos.le (Nat.cast_nonneg _)) intercept_pos

lemma surd_sound (a b : ℤ) (h : surdNonneg a b = true) :
    0 ≤ (a : ℝ) + b * Real.sqrt 3 := by
  unfold surdNonneg at h
  split at h
  · rename_i hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ha | ha
    · positivity
    · have h1 : (a:ℝ)*a ≤ 3*(b:ℝ)*b := by exact_mod_cast ha
      have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
      have h3 : ((b:ℝ)*Real.sqrt 3)^2 = 3*b*b := by rw [mul_pow, sqrt3_sq]; ring
      have h4 : 0 ≤ (b:ℝ)*Real.sqrt 3 := by positivity
      nlinarith
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha,hb2⟩ := h
    have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
    have h1 : 3*(b:ℝ)*b ≤ (a:ℝ)*a := by exact_mod_cast hb2
    have h3 : ((b:ℝ)*Real.sqrt 3)^2 = 3*b*b := by rw [mul_pow, sqrt3_sq]; ring
    nlinarith

lemma within_sound (m : ℕ) (z : Oct) (h : within m z = true) :
    (normSq z : ℝ) ≤ line m ^ 2 := by
  let a : ℤ := 64 - 2 * (m:ℤ)
  let b : ℤ := 2 * (m:ℤ) - 32
  have H := surd_sound (a*a+3*b*b-normSq z) (2*a*b) h
  push_cast at H
  have E : line m = (a:ℝ) + (b:ℝ)*Real.sqrt 3 := by
    dsimp [line,threshold,intercept,a,b]
    push_cast
    ring
  rw [E]
  nlinarith only [H, show ((b:ℝ)*Real.sqrt 3)^2 = 3*b*b by rw [mul_pow,sqrt3_sq]; ring,
    show ((a:ℝ) + b*Real.sqrt 3)^2 = a*a + 2*a*b*Real.sqrt 3 + (b*Real.sqrt 3)^2 by ring]

lemma score_plus (w : Fin 8 → ℝ) (a b : Oct) :
    score w (plus a b) = score w a + score w b := by
  simp [score, coords, plus, Fin.sum_univ_succ, mul_add]
  ring
lemma score_zero (w : Fin 8 → ℝ) : score w zero = 0 := by
  norm_num [score, zero, coords, Fin.sum_univ_succ]

lemma score_le_line (w : Fin 8 → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (z : Oct) (m : ℕ) (h : within m z = true) : score w z ≤ line m := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 8)))
    w (fun i => (coords z i : ℝ))
  have hz : (∑ i, (coords z i : ℝ)^2) = (normSq z:ℝ) := by
    simp [coords, normSq, Fin.sum_univ_succ, pow_two]
    ring
  rw [hw, hz, one_mul] at H
  change score w z ^ 2 ≤ _ at H
  nlinarith [within_sound m z h, line_pos m]

lemma large_size (m : ℕ) (hm : 48 ≤ m) : 128 * (m:ℝ) ≤ line m ^ 2 := by
  have hm' : (48:ℝ) ≤ m := by exact_mod_cast hm
  -- The rational line 392/5 + (m-48) lies between √(128m) and line m.
  have r : (1732:ℝ)/1000 ≤ Real.sqrt 3 := by nlinarith [sqrt3_sq,Real.sqrt_nonneg 3]
  have low : 392/5 + ((m:ℝ)-48) ≤ line m := by
    have := mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ threshold-1 by unfold threshold; linarith [sqrt3_lo])
    unfold line threshold intercept at *
    nlinarith
  have hv := sq_nonneg ((m:ℝ)-48)
  nlinarith [line_pos m, mul_nonneg (show 0 ≤ (m:ℝ)-48 by linarith) (show (0:ℝ) ≤ 144/5 by norm_num),
    mul_self_le_mul_self (show 0 ≤ 392/5+((m:ℝ)-48) by linarith) low]

end BadScience
