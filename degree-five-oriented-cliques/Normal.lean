import Proof
import Terminal

open scoped BigOperators
open Finset
namespace DegreeFiveOClique

abbrev D := Nine ⊕ Nine
def C (T : Equiv.Perm Nine) (B : Nine → Nine → Bool) : D → D → Bool
  | .inl i, .inl j => decide (j = i + 1)
  | .inl i, .inr j => B i j
  | .inr i, .inl j => decide (j = i)
  | .inr i, .inr j => decide (j = T i)

lemma swap_r (A : V → V → Bool) [Fintype V] (x y : V) : r A x y = r A y x := by
  unfold r; simp only [add_comm (a A x y) (a A y x)]
  congr 1
  exact sum_congr rfl (fun _ _ => add_comm _ _)

lemma ri (T : Equiv.Perm Nine) (B : Nine → Nine → Bool) (i j : Nine) :
    r (C T B) (.inl i) (.inl j) =
      b B i j + b B j i +
        (bit (j = i + 1) + bit (i = j + 1) + bit (j = (i+1)+1) + bit (i = (j+1)+1)) := by
  classical
  simp only [r, Fintype.sum_sum_type, a, C, decide_eq_true_eq, bit, b, sum_add_distrib]
  rw [show (∑ x : Nine, (if x = i+1 then 1 else 0) * (if j=x+1 then 1 else 0)) =
      (if j=(i+1)+1 then (1 : ℤ) else 0) by
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]]
  rw [show (∑ x : Nine, (if x = j+1 then 1 else 0) * (if i=x+1 then 1 else 0)) =
      (if i=(j+1)+1 then (1 : ℤ) else 0) by
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]]
  rw [show (∑ x : Nine, (if B i x then 1 else 0) * (if j=x then 1 else 0)) =
      (if B i j then (1 : ℤ) else 0) by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]]
  rw [show (∑ x : Nine, (if B j x then 1 else 0) * (if i=x then 1 else 0)) =
      (if B j i then (1 : ℤ) else 0) by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]]
  ring

lemma rn (T : Equiv.Perm Nine) (B : Nine → Nine → Bool) (i j : Nine) :
    r (C T B) (.inr i) (.inr j) =
      b B i j + b B j i +
        (bit (j = T i) + bit (i = T j) + bit (j = T (T i)) + bit (i = T (T j))) := by
  classical
  simp only [r, Fintype.sum_sum_type, a, C, decide_eq_true_eq, bit, b, sum_add_distrib,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  ring

lemma rcross (T : Equiv.Perm Nine) (B : Nine → Nine → Bool) (i j : Nine) :
    r (C T B) (.inl i) (.inr j) =
      bit (i = j) + b B i j + b B (i + 1) j +
      b B i (T.symm j) + bit (T j = i) + bit (j + 1 = i) := by
  classical
  simp only [r, Fintype.sum_sum_type, a, C, decide_eq_true_eq, bit, b, sum_add_distrib,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [show (∑ x : Nine, if B i x = true then (if j = T x then (1 : ℤ) else 0) else 0) =
      (if B i (T.symm j) = true then (1 : ℤ) else 0) by
        simp_rw [show ∀ x : Nine, j = T x ↔ x = T.symm j from fun x => by
          rw [← T.symm_apply_eq]; exact eq_comm]
        simp_rw [show ∀ x : Nine, (if B i x = true then (if x = T.symm j then (1 : ℤ) else 0) else 0) =
          (if x = T.symm j then (if B i x = true then 1 else 0) else 0) from fun x => by
            by_cases hh : x = T.symm j <;> simp [hh]]
        simp]
  have hh : bit (i=j+1) = bit (j+1=i) := by simp [bit,eq_comm]
  simp only [bit] at hh
  have ht : (if i = T j then (1 : ℤ) else 0) = if T j = i then 1 else 0 := by
    by_cases e : i = T j <;> simp [e, eq_comm]
  rw [hh,ht]
  ring

lemma bits_wide (i j : Nine) (hh : i ≠ j) :
    bit (j = i + 1) + bit (i = j + 1) + bit (j = (i+1)+1) + bit (i = (j+1)+1) =
      bit (wide i j) := by
  revert i j; decide

theorem no_normal (T : Equiv.Perm Nine) (B : Nine → Nine → Bool)
    (hr : ∀ x y, r (C T B) x y = req x y) (hf : ∀ i, T i ≠ i) :
    False := by
  classical
  have hc : ∀ i j, bit (i = j) + b B i j + b B (i + 1) j +
      b B i (T.symm j) + bit (T j = i) + bit (j + 1 = i) = 1 := by
    intro i j
    rw [← rcross, hr]; simp [req]
  have he (i j : Nine) (e : i ≠ j) :
      b B i j + b B j i =
        (if wide i j then 0 else 1) := by
    have H := hr (.inl i) (.inl j)
    rw [ri, bits_wide _ _ e] at H
    simp only [req, Sum.inl.injEq, if_neg e] at H
    unfold bit at H
    by_cases h : wide i j <;> simp [h] at H ⊢ <;> omega
  have bit_nn (p : Prop) [Decidable p] : 0 ≤ bit p := by unfold bit; split <;> omega
  have bit_one (p : Prop) [Decidable p] (h : p) : bit p = 1 := if_pos h
  have hs (i j : Nine) (h : i ≠ j) : widePerm T i j ↔ wide i j := by
    have H := hr (.inr i) (.inr j)
    rw [rn] at H
    simp only [req, Sum.inr.injEq, if_neg h] at H
    rw [he _ _ h] at H
    have h1 := bit_nn (j = T i)
    have h2 := bit_nn (i = T j)
    have h3 := bit_nn (j = T (T i))
    have h4 := bit_nn (i = T (T j))
    constructor
    · intro w
      by_contra q
      rw [if_neg q] at H
      rcases w with e | e | e | e
      · have h := bit_one _ e; omega
      · have h := bit_one _ e; omega
      · have h := bit_one _ e; omega
      · have h := bit_one _ e; omega
    · intro w
      by_contra q
      change ¬ (_ ∨ _ ∨ _ ∨ _) at q
      push_neg at q
      rcases q with ⟨q1,q2,q3,q4⟩
      simp only [if_pos w,bit,if_neg q1,if_neg q2,if_neg q3,if_neg q4] at H
      omega
  have h3 (i : Nine) : T (T (T i)) ≠ i := by
    intro e
    have h := hr (.inr i) (.inr (T i))
    rw [rn] at h
    simp only [req, Sum.inr.injEq, if_neg (Ne.symm (hf i))] at h
    have q1 : bit True = 1 := by simp [bit]
    
    have q4 := bit_one (i = T (T (T i))) e.symm
    have q2 := bit_nn (i = T (T i))
    have q3 := bit_nn (T i = T (T i))
    have ha := b_nonneg B i (T i)
    have hb := b_nonneg B (T i) i
    omega
  have hsq (i j : Nine) : widePerm T i j ↔ wide i j := by
    by_cases h : i=j
    · subst j
      have h2 : T (T i) ≠ i := by
        intro e
        have H := hr (.inr i) (.inr (T i))
        rw [rn] at H
        simp only [req, Sum.inr.injEq, if_neg (Ne.symm (hf i))] at H
        have q1 : bit True = 1 := by simp [bit]
    
        have q2 := bit_one (i = T (T i)) e.symm
        have q3 := bit_nn (T i = T (T i))
        have q4 := bit_nn (i = T (T (T i)))
        have ha := b_nonneg B i (T i)
        have hb := b_nonneg B (T i) i
        omega
      have x : ∀ j : Nine, ¬ wide j j := by decide
      simp [widePerm, Ne.symm (hf i), Ne.symm h2, x i]
    · exact hs i j h
  exact terminal_impossible T B h3 hsq he hc

end DegreeFiveOClique
