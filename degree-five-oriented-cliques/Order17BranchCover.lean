import Order17PlanCheck
import Order17BaseCNF

open Finset

namespace DegreeFiveOClique.Census

def Matches (B : Fin 17 → Fin 17 → Bool) (row : CaseRow) : RowPlan → Prop
  | .split branches => ∃ z ∈ branches, z.flags = rowFlags row + exteriorFlags B ∧
      (hist B 1, hist B 2, hist B 3, hist B 4) ∈ z.allowed
  | _ => True

theorem plan_at {s idx : Nat} {row : CaseRow} (hs : s = 1 ∨ s = 2) (hr : (table s)[idx]? = some row) :
    ∃ plan, (plans s)[idx]? = some plan ∧ checkRow s row plan = true := by
  have all : checkPlans s = true := by
    rcases hs with rfl | rfl
    · exact plans1_ok
    · exact plans2_ok
  have hi := (Array.getElem?_eq_some_iff.mp hr).choose
  have chk := List.all_eq_true.mp all idx (List.mem_range.mpr hi)
  cases he : (plans s)[idx]? with
  | none => simp [he,hr] at chk
  | some plan => exact ⟨plan,rfl,by simpa only [hr,he] using chk⟩

theorem checkRow_sound {B s row plan} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    (chk : checkRow s row plan = true) : Matches B row plan := by
  cases plan with
  | unit | base | strong => trivial
  | split branches =>
    obtain ⟨hn,hf,hw⟩ := histogram_exact h hs p hd
    obtain ⟨hb,hc⟩ := row_budget h hs p hd
    have hr : 0 ≤ rowFlags row := by
      apply sum_nonneg
      intro i _
      unfold extreme
      split <;> decide
    have hm := hist_nonneg B 1
    have ht := hist_nonneg B 4
    have hm' : (hist B 1).toNat ∈ List.range 4 := List.mem_range.mpr (by split at hb <;> omega)
    have ht' : (hist B 4).toNat ∈ List.range 4 := List.mem_range.mpr (by split at hb <;> omega)
    unfold checkRow at chk
    have ok := List.all_eq_true.mp (List.all_eq_true.mp chk _ hm') _ ht'
    have hcap : 0 ≤ pairSum (univ.erase 0) (routeSurplus B) := by
      refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      split
      · exact routeSurplus_nonneg B h _ _
      · exact le_rfl
    have cap : ¬ twiceBudget s (rowFlags row + exteriorFlags B) <
        2 * ((∑ i, row.degrees i) - 12) := by unfold twiceBudget; omega
    have hp : (12 - anchorDelta s - (∑ i, nearDelta s row i) + 2*hist B 1 - 4*hist B 4) / 2 =
        hist B 3 := by omega
    have hq : 12 - hist B 1 - hist B 4 - hist B 3 = hist B 2 := by omega
    obtain ⟨lo,hi⟩ := weight_bounds h hs p hd
    simp only [checkCounts,Int.toNat_of_nonneg hm,Int.toNat_of_nonneg ht,←hf,hp,hq,
      decide_eq_false cap,decide_eq_false (not_lt.mpr lo),decide_eq_false (not_lt.mpr hi),
      Bool.false_or,accepts,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ok

/-- The graph admits a numbered row and its exact base formula, together with
an archived search branch containing the graph's actual exterior histogram
whenever the row is subdivided by the number of extreme outdegrees. -/
theorem order17_branch_cover {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (s idx : Nat) (row : CaseRow) (plan : RowPlan) (B : Fin 17 → Fin 17 → Bool),
      (s = 1 ∨ s = 2) ∧ (table s)[idx]? = some row ∧ (plans s)[idx]? = some plan ∧
      Oclique B ∧ (∀ v, v ≠ 0 → outD B v + inD B v = 5) ∧ PinnedRow B s row ∧
      Matches B row plan ∧ ∃ a, (baseCNF s row).Sat a := by
  obtain ⟨s,idx,row,B,hs,hr,hB,hdeg,p⟩ := order17_pinned_row A h hn hd
  obtain ⟨plan,hpl,chk⟩ := plan_at hs hr
  exact ⟨s,idx,row,plan,B,hs,hr,hpl,hB,hdeg,p,checkRow_sound hB hs p hdeg chk,
    baseCNF_sat hB hs p hdeg⟩

#print axioms order17_branch_cover

end DegreeFiveOClique.Census
