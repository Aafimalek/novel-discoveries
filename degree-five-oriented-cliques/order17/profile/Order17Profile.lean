import Proof

open scoped BigOperators
open Finset

namespace DegreeFiveOClique

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Bool)

private def deg (x : V) : ℤ := outD A x + inD A x
private def wt (x : V) : ℤ := deg A x + 2 * (inD A x * outD A x)

private lemma rowLower (h : Oclique A) (hn : Fintype.card V = 17)
    (x : V) : 16 ≤ ∑ y, r A x y := by
  have H : (∑ y, req x y) ≤ ∑ y, r A x y :=
    sum_le_sum fun y _ => route_lower A h x y
  simpa [sum_req, hn] using H

private lemma arcIn {x y : V} (hx : a A x y = 1) : 1 ≤ inD A y := by
  unfold inD
  calc
    1 = a A x y := hx.symm
    _ ≤ ∑ z, a A z y :=
      single_le_sum (fun z (_ : z ∈ (univ : Finset V)) => a_nonneg A z y) (mem_univ x)

private lemma arcOut {x y : V} (hx : a A x y = 1) : 1 ≤ outD A x := by
  unfold outD
  calc
    1 = a A x y := hx.symm
    _ ≤ ∑ z, a A x z :=
      single_le_sum (fun z (_ : z ∈ (univ : Finset V)) => a_nonneg A x z) (mem_univ y)

theorem order17_minDegree (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ x, outD A x + inD A x ≤ 5)
    (x : V) : 4 ≤ outD A x + inD A x := by
  have hterm (y : V) :
      a A x y * outD A y + a A y x * inD A y ≤ 4 * (a A x y + a A y x) := by
    have h₁ : a A x y * outD A y ≤ 4 * a A x y := by
      rcases a_cases A x y with h0 | h1
      · simp [h0]
      · have hy := arcIn A h1
        have dz := hd y
        simp only [h1, one_mul, mul_one]
        omega
    have h₂ : a A y x * inD A y ≤ 4 * a A y x := by
      rcases a_cases A y x with h0 | h1
      · simp [h0]
      · have hy := arcOut A h1
        have dz := hd y
        simp only [h1, one_mul, mul_one]
        omega
    rw [mul_add]
    exact add_le_add h₁ h₂
  have H := rowLower A h hn x
  rw [sum_route] at H
  have J := sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) => hterm y)
  have he : (∑ y, (a A x y + a A y x)) = outD A x + inD A x := sum_add_distrib
  rw [← mul_sum, he] at J
  change (∑ y, (a A x y * outD A y + a A y x * inD A y)) ≤
    4 * (outD A x + inD A x) at J
  omega

private lemma counts_lower (h : Oclique A) (hn : Fintype.card V = 17) :
    272 ≤ ∑ x, wt A x := by
  have hs : (∑ _x : V, (16 : ℤ)) ≤ ∑ x, ∑ y, r A x y :=
    sum_le_sum (fun x _ => rowLower A h hn x)
  rw [total_route] at hs
  simpa [hn, wt, deg] using hs

private def is4 (x : V) : ℤ := if deg A x = 4 then 1 else 0
private def cnt : ℤ := ∑ x, is4 A x
private def base (x : V) : ℤ := 17 - 5 * is4 A x

private lemma wt_upper {x : V} (hm : 4 ≤ deg A x) (hM : deg A x ≤ 5) :
    wt A x ≤ base A x := by
  have ho := out_nonneg A x
  have hi := in_nonneg A x
  have ho' : outD A x ≤ 5 := by unfold deg at hM; omega
  have hi' : inD A x ≤ 5 := by unfold deg at hM; omega
  unfold wt base is4 deg at *
  interval_cases (outD A x) <;> interval_cases (inD A x) <;> norm_num at *

private lemma wt_deficit_of_large {x : V} (hm : 4 ≤ deg A x) (hM : deg A x ≤ 5)
    (hl : 4 ≤ outD A x ∨ 4 ≤ inD A x) : 4 ≤ base A x - wt A x := by
  have ho := out_nonneg A x
  have hi := in_nonneg A x
  have ho' : outD A x ≤ 5 := by unfold deg at hM; omega
  have hi' : inD A x ≤ 5 := by unfold deg at hM; omega
  unfold wt base is4 deg at *
  interval_cases (outD A x) <;> interval_cases (inD A x) <;> norm_num at *

private lemma sum_base (hn : Fintype.card V = 17) :
    (∑ x, base A x) = 289 - 5 * cnt A := by
  classical
  unfold base cnt
  simp [sum_sub_distrib, ← mul_sum, hn]

private lemma deg_cnt (hn : Fintype.card V = 17)
    (hm : ∀ x, 4 ≤ deg A x) (hM : ∀ x, deg A x ≤ 5) :
    (∑ x, deg A x) = 85 - cnt A := by
  have f (x : V) : deg A x = 5 - is4 A x := by
    unfold is4
    have l := hm x
    have u := hM x
    split <;> omega
  simp [f, sum_sub_distrib, cnt, hn]

private lemma cnt_one_or_three (h : Oclique A) (hn : Fintype.card V = 17)
    (hm : ∀ x, 4 ≤ deg A x) (hM : ∀ x, deg A x ≤ 5) :
    cnt A = 1 ∨ cnt A = 3 := by
  have lb := counts_lower A h hn
  have ub : (∑ x, wt A x) ≤ ∑ y, base A y :=
    sum_le_sum fun x _ => wt_upper A (hm x) (hM x)
  rw [sum_base A hn] at ub
  have nn : 0 ≤ cnt A := by
    apply sum_nonneg
    intro x _
    unfold is4
    split <;> omega
  have eqs : (∑ x, outD A x) = ∑ y, inD A y := by
    unfold outD inD
    exact sum_comm
  have he := deg_cnt A hn hm hM
  change (∑ x, (outD A x + inD A x)) = _ at he
  rw [sum_add_distrib, eqs] at he
  omega

private lemma three_small_semidegrees (h : Oclique A) (hn : Fintype.card V = 17)
    (hm : ∀ x, 4 ≤ deg A x) (hM : ∀ x, deg A x ≤ 5)
    (hk : cnt A = 3) (x : V) : outD A x ≤ 3 ∧ inD A x ≤ 3 := by
  have sumBudget : (∑ y, (base A y - wt A y)) ≤ 2 := by
    rw [sum_sub_distrib, sum_base A hn, hk]
    have := counts_lower A h hn
    omega
  have point := single_le_sum
    (fun y (_ : y ∈ (univ : Finset V)) => sub_nonneg.mpr (wt_upper A (hm y) (hM y)))
    (mem_univ x)
  by_contra hn
  have J := wt_deficit_of_large A (hm x) (hM x) (show 4 ≤ outD A x ∨ 4 ≤ inD A x by omega)
  omega

private lemma continuation_for_small (h : Oclique A) (hn : Fintype.card V = 17)
    (hs : ∀ y, outD A y ≤ 3 ∧ inD A y ≤ 3) {x : V}
    (hx : deg A x = 4) (y : V) :
    (a A x y = 1 → outD A y = 3) ∧ (a A y x = 1 → inD A y = 3) := by
  have term (z : V) : (a A x z * outD A z + a A z x * inD A z) ≤
      3 * (a A x z + a A z x) := by
    rcases hs z with ⟨ho, hi⟩
    rw [mul_add]
    exact add_le_add (by nlinarith [mul_nonneg (a_nonneg A x z) (sub_nonneg.mpr ho)])
      (by nlinarith [mul_nonneg (a_nonneg A z x) (sub_nonneg.mpr hi)])
  have hb : (∑ z, 3 * (a A x z + a A z x)) = 12 := by
    rw [← mul_sum, sum_add_distrib]
    change 3 * deg A x = 12
    norm_num [hx]
  have hl := rowLower A h hn x
  rw [sum_route] at hl
  change 16 ≤ deg A x + _ at hl
  rw [hx] at hl
  have eq (z : V) : a A x z * outD A z + a A z x * inD A z =
        3 * (a A x z + a A z x) := by
    by_contra hne
    have hlt : a A x z * outD A z + a A z x * inD A z <
        3 * (a A x z + a A z x) := lt_of_le_of_ne (term z) hne
    have st := sum_lt_sum (fun z (_ : z ∈ (univ : Finset V)) => term z)
      ⟨z, mem_univ z, hlt⟩
    rw [hb] at st
    omega
  constructor <;> intro h₁
  · have e := eq y
    rw [h₁, one_mul] at e
    rcases a_cases A y x with hh | hh <;> rw [hh] at e <;> simp at e
    · omega
    · have := hs y
      omega
  · have e := eq y
    rw [h₁, one_mul] at e
    rcases a_cases A x y with hh | hh <;> rw [hh] at e <;> simp at e
    · omega
    · have := hs y
      omega

private lemma three_has_balanced (h : Oclique A) (hn : Fintype.card V = 17)
    (hm : ∀ x, 4 ≤ deg A x) (hM : ∀ x, deg A x ≤ 5) (hk : cnt A = 3) :
    ∃ x, deg A x = 4 ∧ outD A x = 2 ∧ inD A x = 2 := by
  by_contra hnobal
  have sc (x : V) : wt A x ≤ base A x - 2 * is4 A x := by
    by_cases hv : deg A x = 4
    · have nb : ¬ (outD A x = 2 ∧ inD A x = 2) :=
        fun hh => hnobal ⟨x,hv,hh⟩
      have h₁ := out_nonneg A x
      have h₂ := in_nonneg A x
      have hp : outD A x ≤ 4 := by unfold deg at hv; omega
      have hq : inD A x ≤ 4 := by unfold deg at hv; omega
      unfold wt base is4
      simp only [hv, if_true]
      unfold deg at hv
      interval_cases (outD A x) <;> interval_cases (inD A x) <;> norm_num at *
    · have J := wt_upper A (hm x) (hM x)
      simpa [is4,hv] using J
  have hu : (∑ x, wt A x) ≤ ∑ x, (base A x - 2 * is4 A x) :=
    sum_le_sum (fun x _ => sc x)
  rw [sum_sub_distrib, sum_base A hn, ← mul_sum] at hu
  change (∑ x, wt A x) ≤ 289 - 5 * cnt A - 2 * cnt A at hu
  rw [hk] at hu
  have := counts_lower A h hn
  omega

private lemma exists_other_small {u : V} (hu : deg A u = 4) (hk : cnt A = 3) :
    ∃ v, v ≠ u ∧ deg A v = 4 := by
  classical
  by_contra hn
  have he (v : V) : is4 A v = if v = u then 1 else 0 := by
    by_cases e : v = u
    · subst v
      simp [is4,hu]
    · have nz : deg A v ≠ 4 := fun h => hn ⟨v,e,h⟩
      simp [is4,e,nz]
  have : cnt A = 1 := by simp [cnt, he]
  omega

theorem order17_degreeProfile (h : Oclique A) (hn : Fintype.card V = 17)
    (hM : ∀ x, outD A x + inD A x ≤ 5) :
    ∃ z, outD A z + inD A z = 4 ∧
      ∀ x, x ≠ z → outD A x + inD A x = 5 := by
  classical
  have hm : ∀ x, 4 ≤ deg A x := order17_minDegree A h hn hM
  have hd : ∀ x, deg A x ≤ 5 := hM
  have kOne : cnt A = 1 := by
    rcases cnt_one_or_three A h hn hm hd with hk | hk
    · exact hk
    · exfalso
      have hs := three_small_semidegrees A h hn hm hd hk
      obtain ⟨u,hu,hout,hin⟩ := three_has_balanced A h hn hm hd hk
      obtain ⟨v,hne,hv⟩ := exists_other_small A hu hk
      rcases h.2.2 u v (Ne.symm hne) with uv | vu | ⟨z,uz,zv⟩ | ⟨z,vz,zu⟩
      · have := (continuation_for_small A h hn hs hv u).2 (a_true A uv)
        omega
      · have := (continuation_for_small A h hn hs hv u).1 (a_true A vu)
        omega
      · have ho := (continuation_for_small A h hn hs hu z).1 (a_true A uz)
        have hi := (continuation_for_small A h hn hs hv z).2 (a_true A zv)
        have hz := hM z
        omega
      · have ho := (continuation_for_small A h hn hs hv z).1 (a_true A vz)
        have hi := (continuation_for_small A h hn hs hu z).2 (a_true A zu)
        have hz := hM z
        omega
  let small : Finset V := univ.filter (fun x => deg A x = 4)
  have hc : (small.card : ℤ) = cnt A := by
    simp [small, cnt, is4, ← sum_filter]
  have hcard : small.card = 1 := by exact_mod_cast (hc.trans kOne)
  obtain ⟨z,hz⟩ := card_eq_one.mp hcard
  have zmem : z ∈ small := by simp [hz]
  have zSmall : deg A z = 4 := (mem_filter.mp (show z ∈ univ.filter
    (fun x => deg A x = 4) from zmem)).2
  refine ⟨z,zSmall,?_⟩
  intro x hx
  have nx : deg A x ≠ 4 := by
    intro he
    have xm : x ∈ small := by simp [small, he]
    rw [hz] at xm
    exact hx (mem_singleton.mp xm)
  change deg A x = 5
  have l := hm x
  have u := hd x
  omega

#print axioms order17_minDegree
#print axioms order17_degreeProfile

end DegreeFiveOClique
