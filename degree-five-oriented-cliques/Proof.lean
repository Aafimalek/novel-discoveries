import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Finset

namespace DegreeFiveOClique

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

variable {V : Type*} [Fintype V] [DecidableEq V]

def Oclique (A : V → V → Bool) : Prop :=
  (∀ v, A v v = false) ∧
  (∀ v w, A v w = true → A w v = false) ∧
  (∀ v w, v ≠ w →
    A v w = true ∨ A w v = true ∨
    (∃ z, A v z = true ∧ A z w = true) ∨
    (∃ z, A w z = true ∧ A z v = true))

def a (A : V → V → Bool) (x y : V) : ℤ := if A x y then 1 else 0

def outD (A : V → V → Bool) (x : V) : ℤ := ∑ y, a A x y
def inD (A : V → V → Bool) (x : V) : ℤ := ∑ y, a A y x

def r (A : V → V → Bool) (x y : V) : ℤ :=
  a A x y + a A y x + ∑ z, (a A x z * a A z y + a A y z * a A z x)

variable (A : V → V → Bool)

lemma a_cases (x y : V) : a A x y = 0 ∨ a A x y = 1 := by
  simp only [a]; split <;> simp_all

lemma a_nonneg (x y : V) : 0 ≤ a A x y := by
  rcases a_cases A x y with h | h <;> omega

lemma out_nonneg (x : V) : 0 ≤ outD A x :=
  Finset.sum_nonneg fun y _ => a_nonneg A x y

lemma in_nonneg (x : V) : 0 ≤ inD A x :=
  Finset.sum_nonneg fun y _ => a_nonneg A y x

lemma a_true {v w : V} (h : A v w = true) : a A v w = 1 := by simp [a,h]

lemma route_lower (h : Oclique A) (x y : V) :
    (if x = y then 0 else 1) ≤ r A x y := by
  have nn (z : V) : 0 ≤ a A x z * a A z y + a A y z * a A z x :=
    add_nonneg (mul_nonneg (a_nonneg A ..) (a_nonneg A ..))
               (mul_nonneg (a_nonneg A ..) (a_nonneg A ..))
  have nsum := Finset.sum_nonneg fun z (_ : z ∈ (univ : Finset V)) => nn z
  by_cases e : x = y
  · simp only [if_pos e, r]
    exact add_nonneg (add_nonneg (a_nonneg A ..) (a_nonneg A ..)) nsum
  · simp only [if_neg e, r]
    rcases h.2.2 x y e with t | t | ⟨z,hs,ht⟩ | ⟨z,hs,ht⟩
    · have := a_true A t
      have := a_nonneg A y x
      omega
    · have := a_true A t
      have := a_nonneg A x y
      omega
    · have hz := Finset.single_le_sum (fun z (_ : z ∈ (univ : Finset V)) => nn z) (mem_univ z)
      rw [a_true A hs, a_true A ht, one_mul] at hz
      have := mul_nonneg (a_nonneg A y z) (a_nonneg A z x)
      have := a_nonneg A x y
      have := a_nonneg A y x
      omega
    · have hz := Finset.single_le_sum (fun z (_ : z ∈ (univ : Finset V)) => nn z) (mem_univ z)
      rw [a_true A hs, a_true A ht, one_mul] at hz
      have := mul_nonneg (a_nonneg A x z) (a_nonneg A z y)
      have := a_nonneg A x y
      have := a_nonneg A y x
      omega

lemma sum_route (x : V) :
    ∑ y, r A x y = outD A x + inD A x +
       ∑ z, (a A x z * outD A z + a A z x * inD A z) := by
  unfold r
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ y, ∑ z, a A x z * a A z y) = ∑ z, a A x z * outD A z := by
    rw [Finset.sum_comm]
    simp [outD, Finset.mul_sum]
  have h2 : (∑ y, ∑ z, a A y z * a A z x) = ∑ z, a A z x * inD A z := by
    rw [Finset.sum_comm]
    simp [inD, Finset.mul_sum, mul_comm]
  rw [h1,h2]
  rfl

lemma sum_prod (u v : V → ℤ) :
    (∑ x, ∑ z, (a A x z * u z + a A z x * v z)) =
    ∑ z, (inD A z * u z + outD A z * v z) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, inD, outD, Finset.sum_mul]

lemma total_route :
    ∑ x, ∑ y, r A x y =
    ∑ x, (outD A x + inD A x + 2 * (inD A x * outD A x)) := by
  simp only [sum_route A, Finset.sum_add_distrib]
  have hp := sum_prod A (outD A) (inD A)
  simp only [Finset.sum_add_distrib] at hp
  rw [hp]
  simp only [mul_comm (outD A _) (inD A _), Finset.mul_sum, two_mul, sum_add_distrib]

lemma weight_bound (i o : ℤ) (hi : 0 ≤ i) (ho : 0 ≤ o) (h : i + o ≤ 5) :
    o + i + 2 * (i * o) ≤ 17 := by
  have hi' : i ≤ 5 := by omega
  have ho' : o ≤ 5 := by omega
  interval_cases i <;> interval_cases o <;> norm_num at *

lemma weight_eq (i o : ℤ) (hi : 0 ≤ i) (ho : 0 ≤ o) (h : i + o ≤ 5)
    (hw : o + i + 2 * (i * o) = 17) :
    (i = 2 ∧ o = 3) ∨ (i = 3 ∧ o = 2) := by
  have hi' : i ≤ 5 := by omega
  have ho' : o ≤ 5 := by omega
  interval_cases i <;> interval_cases o <;> norm_num at *

def req (x y : V) : ℤ := if x = y then 0 else 1

lemma sum_req (x : V) : ∑ y, req x y = (Fintype.card V : ℤ) - 1 := by
  simp only [req, show (fun y : V => if x = y then (0 : ℤ) else 1) =
      (fun y : V => (1 : ℤ) - if y = x then 1 else 0) from by
        funext y
        by_cases h : y = x
        · simp [h]
        · simp [h, Ne.symm h]]
  simp [Finset.sum_sub_distrib]

lemma total_req : ∑ x : V, ∑ y : V, req x y =
    (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  simp [sum_req] <;> ring

theorem upper18 (h : Oclique A) (d : ∀ x, inD A x + outD A x ≤ 5) :
    Fintype.card V ≤ 18 := by
  have hl : ∑ x, ∑ y, req x y ≤ ∑ x, ∑ y, r A x y :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => route_lower A h x y
  have hu : ∑ x, (outD A x + inD A x + 2 * (inD A x * outD A x)) ≤
      ∑ _ : V, (17 : ℤ) :=
    Finset.sum_le_sum fun x _ => weight_bound _ _ (in_nonneg A x) (out_nonneg A x) (d x)
  have hle := hl.trans ((total_route A).le.trans hu)
  rw [total_req (V := V)] at hle
  simp only [sum_const, card_univ, nsmul_eq_mul] at hle
  by_contra hn
  have H : (19 : ℤ) ≤ Fintype.card V := by exact_mod_cast (show 19 ≤ Fintype.card V by omega)
  nlinarith [mul_pos (show (0 : ℤ) < Fintype.card V by omega)
    (show (0 : ℤ) < (Fintype.card V : ℤ) - 18 by omega)]

lemma saturation (h : Oclique A) (d : ∀ x, inD A x + outD A x ≤ 5)
    (hn : Fintype.card V = 18) :
    (∀ x y, r A x y = req x y) ∧
    (∀ x, (inD A x = 2 ∧ outD A x = 3) ∨ (inD A x = 3 ∧ outD A x = 2)) := by
  let w (x : V) := outD A x + inD A x + 2 * (inD A x * outD A x)
  have hl (x y : V) : req x y ≤ r A x y := route_lower A h x y
  have hw (x : V) : w x ≤ 17 := weight_bound _ _ (in_nonneg A x) (out_nonneg A x) (d x)
  have hl' (x : V) : (∑ y, req x y) ≤ ∑ y, r A x y :=
    sum_le_sum fun y _ => hl x y
  have hL : (∑ x, ∑ y, req x y) ≤ ∑ x, ∑ y, r A x y := sum_le_sum fun x _ => hl' x
  have hU : ∑ x, w x ≤ ∑ _ : V, (17 : ℤ) := sum_le_sum fun x _ => hw x
  have ht : (∑ x, ∑ y, r A x y) = ∑ x, w x := total_route A
  have hl0 : (∑ x : V, ∑ y : V, req x y) = 306 := by norm_num [total_req, hn]
  have hu0 : (∑ _ : V, (17 : ℤ)) = 306 := by norm_num [hn]
  constructor
  · intro x y
    by_contra hx
    have h1 : (∑ z, req x z) < ∑ z, r A x z :=
      sum_lt_sum (fun z _ => hl x z) ⟨y, mem_univ y, lt_of_le_of_ne (hl x y) (Ne.symm hx)⟩
    have h2 : (∑ z, ∑ u, req z u) < ∑ z, ∑ u, r A z u :=
      sum_lt_sum (fun z _ => hl' z) ⟨x, mem_univ x, h1⟩
    omega
  · intro x
    apply weight_eq _ _ (in_nonneg A x) (out_nonneg A x) (d x)
    change w x = 17
    by_contra hx
    have h1 : ∑ z, w z < ∑ _ : V, (17 : ℤ) :=
      sum_lt_sum (fun z _ => hw z) ⟨x, mem_univ x, lt_of_le_of_ne (hw x) hx⟩
    omega

def t (A : V → V → Bool) (v : V) : ℤ := outD A v - inD A v
def U (A : V → V → Bool) (v : V) : ℤ := ∑ x, a A v x * t A x
def W (A : V → V → Bool) (v : V) : ℤ := ∑ x, a A x v * t A x

lemma sum_t : ∑ v, t A v = 0 := by
  simp only [t, sum_sub_distrib, outD, inD]
  rw [sum_comm]
  exact sub_self _

lemma UW_difference (hr : ∀ x y, r A x y = req x y)
    (hd : ∀ x, outD A x + inD A x = 5)
    (hn : Fintype.card V = 18) (x : V) : U A x - W A x = -1 := by
  have h := sum_route A x
  simp only [hr, sum_req, hn, Nat.cast_ofNat, hd] at h
  have H (z : V) : t A z = 2 * outD A z - 5 ∧ t A z = 5 - 2 * inD A z := by
    dsimp [t]; have := hd z; omega
  have hL (z : V) :
      a A x z * t A z - a A z x * t A z =
      2 * (a A x z * outD A z + a A z x * inD A z) -
      5 * (a A x z + a A z x) := by
    conv_lhs =>
      congr
      · rw [(H z).1]
      · rw [(H z).2]
    ring
  have hu : U A x - W A x =
      2 * (∑ z, (a A x z * outD A z + a A z x * inD A z)) -
      5 * (outD A x + inD A x) := by
    have haux : (∑ z, (a A x z + a A z x)) = outD A x + inD A x := sum_add_distrib
    rw [← haux]
    simp only [U, W, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun z _ => hL z)
  have := hd x
  omega

def sameOut (A : V → V → Bool) (x : V) : ℤ :=
  ∑ y, if t A x = t A y then a A x y else 0

def sameIn (A : V → V → Bool) (x : V) : ℤ :=
  ∑ y, if t A x = t A y then a A y x else 0

lemma weighted_split (hd : ∀ x, t A x = 1 ∨ t A x = -1) (x : V) :
    t A x * U A x = 2 * sameOut A x - outD A x ∧
    t A x * W A x = 2 * sameIn A x - inD A x := by
  constructor
  · simp only [U, sameOut, outD, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rcases hd x with h | h <;> rcases hd y with k | k <;> simp [h,k] <;> ring
  · simp only [W, sameIn, inD, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rcases hd x with h | h <;> rcases hd y with k | k <;> simp [h,k] <;> ring

lemma weighted_req (hd : ∀ x, t A x = 1 ∨ t A x = -1) (hn : Fintype.card V = 18) :
    ∑ x, ∑ y, t A x * req x y * t A y = -18 := by
  have h0 := sum_t A
  have hout (x : V) : ∑ y, t A x * req x y * t A y = -1 := by
    have hr (y : V) : t A x * req x y * t A y =
        t A x * t A y - (if y = x then 1 else 0) := by
      by_cases e : y = x
      · subst y
        rcases hd x with h | h <;> simp [req,h]
      · simp [req,Ne.symm e,e]
    simp only [hr, sum_sub_distrib, ← mul_sum, h0, mul_zero]
    simp
  simp [hout, hn]

lemma weighted_route :
    ∑ x, ∑ y, t A x * r A x y * t A y =
    ∑ z, (t A z * U A z + t A z * W A z + 2 * (U A z * W A z)) := by
  classical
  let f (x y : V) := t A x * a A x y * t A y
  let g (x y z : V) := t A x * a A x z * a A z y * t A y
  have step (x y : V) : t A x * r A x y * t A y =
      f x y + f y x + ∑ z, (g x y z + g y x z) := by
    simp only [r, f, g, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · ring
    apply sum_congr rfl
    intro z _
    ring
  have H (z : V) : (∑ x, ∑ y, g x y z) = U A z * W A z := by
    simp only [W, U, g, Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have triple_swap (K : V → V → V → ℤ) :
      (∑ x, ∑ y, ∑ z, K x y z) = ∑ z, ∑ x, ∑ y, K x y z := by
    calc
      (∑ x, ∑ y, ∑ z, K x y z) = ∑ x, ∑ z, ∑ y, K x y z :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have h1 (x : V) : ∑ y, f x y = t A x * U A x := by
    simp only [U, Finset.mul_sum, f]; exact sum_congr rfl fun _ _ => by ring
  have h2 (x : V) : ∑ y, f y x = t A x * W A x := by
    simp only [W, Finset.mul_sum, f]; exact sum_congr rfl fun _ _ => by ring
  have h3 (z : V) : (∑ x, ∑ y, g y x z) = U A z * W A z := by
    rw [sum_comm]; exact H z
  simp only [step, sum_add_distrib]
  rw [triple_swap g, triple_swap (fun x y z => g y x z)]
  simp only [h1,h2,H,h3, two_mul, sum_add_distrib, mul_comm (W A _) (U A _)]

lemma internal_one (hr : ∀ x y, r A x y = req x y)
    (hd : ∀ x, (inD A x = 2 ∧ outD A x = 3) ∨
        (inD A x = 3 ∧ outD A x = 2)) (hn : Fintype.card V = 18) :
    ∀ x, sameOut A x = 1 ∧ sameIn A x = 1 := by
  have ht (x : V) : t A x = 1 ∨ t A x = -1 := by
    rcases hd x with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [t,h,k]
  have h5 (x : V) : outD A x + inD A x = 5 := by
    rcases hd x with ⟨h,k⟩ | ⟨h,k⟩ <;> omega
  have hin (x : V) : sameIn A x = sameOut A x := by
    have hs := weighted_split A ht x
    have hdiff := UW_difference A hr h5 hn x
    rcases hd x with ⟨h,k⟩ | ⟨h,k⟩
    · have hv : t A x = 1 := by simp [t,h,k]
      simp only [hv, one_mul, h, k] at hs
      omega
    · have hv : t A x = -1 := by simp [t,h,k]
      norm_num [hv,h,k] at hs
      omega
  have heq (x : V) :
      t A x * U A x + t A x * W A x + 2 * (U A x * W A x) =
      8 * (sameOut A x - 1)^2 - 1 := by
    have hs := weighted_split A ht x
    rw [hin x] at hs
    rcases hd x with ⟨h,k⟩ | ⟨h,k⟩
    · have hv : t A x = 1 := by simp [t,h,k]
      simp only [hv,h,k,one_mul] at hs ⊢
      rw [hs.1,hs.2]; ring
    · have hv : t A x = -1 := by simp [t,h,k]
      have h1 : U A x = 2 - 2 * sameOut A x := by
        have hh := hs.1
        rw [hv,k] at hh
        linarith
      have h2 : W A x = 3 - 2 * sameOut A x := by
        have hh := hs.2
        rw [hv,h] at hh
        linarith
      rw [h1,h2,hv]; ring
  have H := weighted_route A
  simp only [hr, weighted_req A ht hn, heq, sum_sub_distrib, ← mul_sum] at H
  simp only [sum_const, card_univ, hn, nsmul_eq_mul, Nat.cast_ofNat] at H
  intro x
  have hsum : ∑ x, (sameOut A x - 1)^2 = 0 := by linarith
  have hle := Finset.single_le_sum
    (fun y (_ : y ∈ (univ : Finset V)) => sq_nonneg (sameOut A y - 1)) (mem_univ x)
  rw [hsum] at hle
  have hs : sameOut A x = 1 := by
    by_contra hn
    have hne : sameOut A x - 1 ≠ 0 := sub_ne_zero.mpr hn
    have hp := sq_pos_of_ne_zero hne
    omega
  exact ⟨hs, (hin x).trans hs⟩

end DegreeFiveOClique
