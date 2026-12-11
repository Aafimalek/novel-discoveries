import Order17Budget

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Bool)

private lemma arc_false {u v : V} (h : A u v = false) : a A u v = 0 := by
  simp [a, h]

private lemma source_incoming {s : V} (hs : inD A s = 0) (v : V) : a A v s = 0 := by
  have hle : a A v s ≤ inD A s :=
    single_le_sum (fun u _ => a_nonneg A u s) (mem_univ v)
  have := a_nonneg A v s
  omega

private lemma no_unique_source (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) {s : V} (hs : inD A s = 0)
    (hu : ∀ v, r A s v = req s v) : False := by
  classical
  let B := univ.filter (fun v => A s v = true)
  let bin (v : V) : ℤ := ∑ u ∈ B, a A u v
  let bout (v : V) : ℤ := ∑ u ∈ B, a A v u
  let d : ℤ := outD A s
  have a_indicator (v : V) : a A s v = if v ∈ B then 1 else 0 := by
    simp [B, a]
  have hb : (B.card : ℤ) = d := by
    simp [d, outD, a_indicator, ← sum_filter]
  have hprod (v : V) :
      (∑ u, a A s u * a A u v) = bin v := by
    simp only [a_indicator, ite_mul, one_mul, zero_mul, bin]
    rw [← sum_filter]
    congr 1
    ext u
    simp
  have hr (v : V) : a A s v + bin v = req s v := by
    have he := hu v
    simpa [r, source_incoming A hs, sum_add_distrib, hprod] using he
  have hbin_le (v : V) : bin v ≤ 1 := by
    have := a_nonneg A s v
    have := hr v
    unfold req at this
    split at this <;> omega
  have independent {u v : V} (hu : u ∈ B) (hv : v ∈ B) : a A u v = 0 := by
    have hv' : a A s v = 1 := by simp [a_indicator, hv]
    have hs' : s ≠ v := by
      intro he
      have hloop := h.1 s
      rw [← he, arc_false A hloop] at hv'
      contradiction
    have hzero : bin v = 0 := by
      have hv'' := hr v
      rw [hv', req, if_neg hs'] at hv''
      omega
    have hle : a A u v ≤ bin v :=
      single_le_sum (fun w _ => a_nonneg A w v) hu
    have := a_nonneg A u v
    omega
  have hpair (u v : V) (hu : u ∈ B) (hv : v ∈ B) :
      r A u v = ∑ w, (a A u w * a A w v + a A v w * a A w u) := by
    simp [r, independent hu hv, independent hv hu]
  have hsum_req (u : V) (hu : u ∈ B) : ∑ v ∈ B, req u v = d - 1 := by
    have ht : ∀ v : V, req u v = 1 - if v = u then 1 else 0 := by
      intro v
      by_cases h : u = v
      · simp [req, h]
      · simp [req, h, Ne.symm h]
    simp [ht, sum_sub_distrib, hu, hb]
  have hpair_count :
      (∑ u ∈ B, ∑ v ∈ B, r A u v) = 2 * ∑ w, bin w * bout w := by
    calc
      _ = ∑ u ∈ B, ∑ v ∈ B, ∑ w, (a A u w * a A w v + a A v w * a A w u) := by
        exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => hpair u v hu hv
      _ = ∑ u ∈ B, ∑ w, ∑ v ∈ B, (a A u w * a A w v + a A v w * a A w u) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ w, ∑ u ∈ B, ∑ v ∈ B, (a A u w * a A w v + a A v w * a A w u) :=
        sum_comm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro w _
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, bin, bout]
        ring
  have hclique : d * (d - 1) ≤ 2 * ∑ w, bin w * bout w := by
    rw [← hpair_count]
    calc
      _ = ∑ _ ∈ B, (d - 1) := by simp [hb]; ring
      _ ≤ ∑ u ∈ B, ∑ v ∈ B, r A u v := by
        exact sum_le_sum fun u hu => by
          rw [← hsum_req u hu]
          exact sum_le_sum fun v _ => route_lower A h u v
  have hin_count : (∑ v, bin v) = 16 - d := by
    have H : (∑ v, (a A s v + bin v)) = ∑ v, req s v :=
      congrArg (fun f : V → ℤ => ∑ v, f v) (funext hr)
    rw [sum_add_distrib, sum_req, hn] at H
    change d + (∑ v, bin v) = _ at H
    omega
  have hsumdeg : (∑ v, bin v) + (∑ v, bout v) ≤ 5 * d := by
    unfold bin bout
    rw [sum_comm (s := univ) (t := B), sum_comm (s := univ) (t := B), ← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ B, (5 : ℤ) := sum_le_sum fun v _ => hd v
      _ = _ := by simp [hb, mul_comm]
  have hbs : bout s = d := by
    have he (u : V) (hu : u ∈ B) : a A s u = 1 := by simp [a_indicator, hu]
    change (∑ u ∈ B, a A s u) = d
    rw [sum_congr rfl he]
    simpa using hb
  have hbzero : bin s = 0 := by simp [bin, source_incoming A hs]
  have hupper : (∑ v, bin v * bout v) ≤ (∑ v, bout v) - d := by
    have hpoint (v : V) : 0 ≤ bout v := sum_nonneg fun _ _ => a_nonneg A _ _
    have hle : (∑ v ∈ univ.erase s, bin v * bout v) ≤ ∑ v ∈ univ.erase s, bout v :=
      sum_le_sum fun v _ => by simpa using mul_le_mul_of_nonneg_right (hbin_le v) (hpoint v)
    rw [← sum_erase_add _ _ (mem_univ s), ← sum_erase_add _ _ (mem_univ s), hbzero, zero_mul, hbs]
    omega
  have hmin := order17_minDegree A h hn hd s
  have hmax := hd s
  change 4 ≤ d + inD A s at hmin
  change d + inD A s ≤ 5 at hmax
  rw [hs, add_zero] at hmin hmax
  interval_cases d <;> norm_num at * <;> omega

private lemma row_eq_of_total_eq_zero (h : Oclique A)
    (hzero : (∑ x, ∑ y, routeSurplus A x y) ≤ 0) (x y : V) :
    r A x y = req x y := by
  have hrow (v : V) : 0 ≤ ∑ w, routeSurplus A v w :=
    sum_nonneg fun _ _ => routeSurplus_nonneg A h _ _
  have hle := single_le_sum (fun v (_ : v ∈ univ) => hrow v) (mem_univ x)
  have hpoint : routeSurplus A x y ≤ ∑ w, routeSurplus A x w :=
    single_le_sum (fun w _ => routeSurplus_nonneg A h x w) (mem_univ y)
  have hn := routeSurplus_nonneg A h x y
  exact sub_eq_zero.mp (le_antisymm (hpoint.trans (hle.trans hzero)) hn)

theorem order17_positive_in (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) (s : V) : 0 < inD A s := by
  classical
  by_contra! hnonpos
  have hs : inD A s = 0 := le_antisymm hnonpos (in_nonneg A s)
  apply no_unique_source A h hn hd hs
  obtain ⟨z, hz, hdeg⟩ := order17_degreeProfile A h hn hd
  have ht := order17_routeSurplus A hn hz hdeg
  have htotal (x : V) (hx : x ≠ z) : splitLoss A x ≤ ∑ y ∈ univ.erase z, splitLoss A y :=
    single_le_sum (fun y _ => splitLoss_nonneg A y) (mem_erase.mpr ⟨hx, mem_univ x⟩)
  intro v
  by_cases he : s = z
  · subst z
    have ho : outD A s = 4 := by omega
    have hsq : (outD A s - 2)^2 = 4 := by norm_num [ho]
    rw [hsq] at ht
    by_cases hlarge : ∃ x, x ≠ s ∧ 4 ≤ outD A x
    · obtain ⟨x, hx, hlarge⟩ := hlarge
      have hp : 2 ≤ splitLoss A x := by
        unfold splitLoss
        nlinarith [mul_nonneg (show 0 ≤ outD A x - 4 by omega)
          (show 0 ≤ outD A x - 1 by omega)]
      exact row_eq_of_total_eq_zero A h (by linarith [htotal x hx]) s v
    · push_neg at hlarge
      have hsupper (x : V) : a A s x * outD A x ≤ 3 * a A s x := by
        by_cases hx : x = s
        · subst x
          simp [arc_false A (h.1 s)]
        · have hb : outD A x ≤ 3 := by have := hlarge x hx; omega
          simpa only [mul_comm (a A s x) 3] using
            mul_le_mul_of_nonneg_left hb (a_nonneg A s x)
      have hrow := sum_route A s
      simp only [hs, source_incoming A hs, zero_mul, add_zero] at hrow
      have hbound := sum_le_sum (fun x (_ : x ∈ univ) => hsupper x)
      rw [← mul_sum] at hbound
      change (∑ x, a A s x * outD A x) ≤ 3 * outD A s at hbound
      have hdemand := sum_req (V := V) s
      rw [hn] at hdemand
      norm_num at hdemand
      have hpoint : routeSurplus A s v ≤ ∑ x, routeSurplus A s x :=
        single_le_sum (fun x _ => routeSurplus_nonneg A h s x) (mem_univ v)
      have hp := routeSurplus_nonneg A h s v
      rw [show (∑ x, routeSurplus A s x) = (∑ x, r A s x) - ∑ x, req s x by
        exact sum_sub_distrib] at hpoint
      unfold routeSurplus at hpoint hp
      omega
  · have ho : outD A s = 5 := by have := hdeg s he; omega
    have hl : splitLoss A s = 6 := by norm_num [splitLoss, ho]
    have hsquare : 0 ≤ (outD A z - 2)^2 := sq_nonneg _
    exact row_eq_of_total_eq_zero A h (by linarith [htotal s he]) s v

lemma oclique_reverse (h : Oclique A) : Oclique (fun x y => A y x) := by
  refine ⟨h.1, fun x y => h.2.1 y x, ?_⟩
  intro x y hxy
  rcases h.2.2 y x (Ne.symm hxy) with hyx | hxy' | ⟨z,hyz,hzx⟩ | ⟨z,hxz,hzy⟩
  · exact Or.inl hyx
  · exact Or.inr (Or.inl hxy')
  · exact Or.inr (Or.inr (Or.inl ⟨z,hzx,hyz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z,hzy,hxz⟩))

theorem order17_positive_out (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) (s : V) : 0 < outD A s := by
  exact order17_positive_in (fun x y => A y x) (oclique_reverse A h) hn
    (fun v => by change inD A v + outD A v ≤ 5; simpa only [add_comm] using hd v) s

/-- The first case split fixes the order-four anchor at vertex zero and uses
arc reversal so that it has one or two outneighbors. -/
theorem order17_anchorCases (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ B : Fin 17 → Fin 17 → Bool, Oclique B ∧
      outD B 0 + inD B 0 = 4 ∧ (outD B 0 = 1 ∨ outD B 0 = 2) ∧
      ∀ v, v ≠ 0 → outD B v + inD B v = 5 := by
  obtain ⟨B, hB, hzero, hrest⟩ := order17_relabel A h hn hd
  have hmax (v : Fin 17) : outD B v + inD B v ≤ 5 := by
    by_cases hv : v = 0
    · subst v
      omega
    · have := hrest v hv
      omega
  have hi := order17_positive_in B hB (by simp) hmax 0
  have ho := order17_positive_out B hB (by simp) hmax 0
  by_cases hc : outD B 0 ≤ 2
  · exact ⟨B, hB, hzero, by omega, hrest⟩
  · refine ⟨fun x y => B y x, oclique_reverse B hB, ?_, ?_, ?_⟩
    · change inD B 0 + outD B 0 = 4
      omega
    · change inD B 0 = 1 ∨ inD B 0 = 2
      omega
    · intro v hv
      change inD B v + outD B v = 5
      have := hrest v hv
      omega

/-- Exact imbalance penalty at the sixteen degree-five vertices. -/
theorem order17_splitLossTotal (h : Oclique A) (hn : Fintype.card V = 17)
    {z : V} (hz : outD A z + inD A z = 4)
    (hdeg : ∀ x, x ≠ z → outD A x + inD A x = 5) :
    (∑ x ∈ univ.erase z, splitLoss A x) =
      2 * (((univ.erase z).filter (fun x => outD A x = 1 ∨ outD A x = 4)).card : ℤ) := by
  let unbalanced := (univ.erase z).filter (fun x => outD A x = 1 ∨ outD A x = 4)
  have hd (v : V) : outD A v + inD A v ≤ 5 := by
    by_cases hv : v = z
    · subst v
      omega
    · have := hdeg v hv
      omega
  have hp (x : V) (hx : x ∈ univ.erase z) :
      splitLoss A x = if outD A x = 1 ∨ outD A x = 4 then 2 else 0 := by
    have hxo := order17_positive_out A h hn hd x
    have hxi := order17_positive_in A h hn hd x
    have hxd := hdeg x (ne_of_mem_erase hx)
    have hlow : 1 ≤ outD A x := by omega
    have hupp : outD A x ≤ 4 := by omega
    unfold splitLoss
    interval_cases (outD A x) <;> norm_num
  have hcost : (∑ x ∈ univ.erase z, splitLoss A x) = 2 * (unbalanced.card : ℤ) := by
    rw [sum_congr rfl hp, ← sum_filter]
    simp [unbalanced, mul_comm]
  exact hcost

/-- At order 17 every imbalanced degree-five vertex spends two routes
of the global surplus. The anchor's continuations account for the surplus
in its row after the four direct arcs. -/
theorem order17_continuationBudget (h : Oclique A) (hn : Fintype.card V = 17)
    {z : V} (hz : outD A z + inD A z = 4)
    (hdeg : ∀ x, x ≠ z → outD A x + inD A x = 5) :
    let continues := ∑ x, (a A z x * outD A x + a A x z * inD A x)
    let unbalanced := (univ.erase z).filter (fun x => outD A x = 1 ∨ outD A x = 4)
    12 ≤ continues ∧ continues ≤
      18 - (outD A z - 2)^2 - 2 * (unbalanced.card : ℤ) := by
  classical
  let continues := ∑ x, (a A z x * outD A x + a A x z * inD A x)
  let unbalanced := (univ.erase z).filter (fun x => outD A x = 1 ∨ outD A x = 4)
  change 12 ≤ continues ∧ continues ≤ 18 - _ - 2 * (unbalanced.card : ℤ)
  have hcost : (∑ x ∈ univ.erase z, splitLoss A x) = 2 * (unbalanced.card : ℤ) :=
    order17_splitLossTotal A h hn hz hdeg
  have hrow : (∑ y, routeSurplus A z y) = continues - 12 := by
    simp only [routeSurplus, sum_sub_distrib, sum_route, sum_req, hn, hz, continues]
    norm_num <;> ring
  have hpos : 0 ≤ ∑ y, routeSurplus A z y :=
    sum_nonneg fun y _ => routeSurplus_nonneg A h z y
  have hb := order17_anchorBudget A h hn hz hdeg
  rw [hrow] at hpos hb
  rw [hcost] at hb
  omega

#print axioms order17_positive_in
#print axioms order17_positive_out
#print axioms order17_anchorCases
#print axioms order17_continuationBudget

end DegreeFiveOClique
