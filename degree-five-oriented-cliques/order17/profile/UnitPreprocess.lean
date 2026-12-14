import Std.Sat.CNF

open Std.Sat

namespace CaseCNF

/-- Remove literals made false by the already-derived units. -/
def dropFalsified (units : List (Literal Nat)) (clause : CNF.Clause Nat) : CNF.Clause Nat :=
  clause.filter fun l => decide ((l.1, !l.2) ∉ units)

theorem dropFalsified_eval (asg : Nat → Bool) (units : List (Literal Nat))
    (h : ∀ l ∈ units, asg l.1 = l.2) (clause : CNF.Clause Nat) :
    (dropFalsified units clause).eval asg = clause.eval asg := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
    obtain ⟨v,b⟩ := lit
    by_cases hn : (v, !b) ∈ units
    · have hv := h (v, !b) hn
      cases b <;> simp_all [dropFalsified, CNF.Clause.eval_cons]
    · simp [dropFalsified, hn, ← ih]

/-- Every learned unit has one original clause whose other literals
were made false by earlier learned units. -/
inductive DerivedUnits (full : CNF Nat) : List (Literal Nat) → Prop
  | nil : DerivedUnits full []
  | step {units : List (Literal Nat)} {clause : CNF.Clause Nat} {l : Literal Nat} :
      DerivedUnits full units → clause ∈ full →
      dropFalsified units clause = [l] → DerivedUnits full (l :: units)

theorem DerivedUnits.valid {full : CNF Nat} {units : List (Literal Nat)}
    (h : DerivedUnits full units) (asg : Nat → Bool) (hs : full.Sat asg) :
    ∀ l ∈ units, asg l.1 = l.2 := by
  induction h with
  | nil => simp
  | @step units clause unit _ hm hreduce ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · have hc := List.all_eq_true.mp hs _ hm
      have he := dropFalsified_eval asg units ih clause
      rw [hreduce, hc] at he
      simpa using he
    · exact ih l hl

/-- A refutation on a unit-simplified dependency core lifts to the full CNF
when each core clause is traced to the corresponding original clause. -/
theorem unsat_of_reduced_core {full core : CNF Nat} {units : List (Literal Nat)}
    (hu : DerivedUnits full units)
    (hlink : ∀ clause ∈ core, ∃ original ∈ full, dropFalsified units original = clause)
    (hcore : core.Unsat) : full.Unsat := by
  intro asg
  apply eq_false_of_ne_true
  intro hfull
  have hc : core.Sat asg := by
    apply List.all_eq_true.mpr
    intro c hm
    obtain ⟨original, ho, he⟩ := hlink c hm
    rw [← he, dropFalsified_eval asg _ (hu.valid asg hfull)]
    exact List.all_eq_true.mp hfull original ho
  exact Bool.false_ne_true ((hcore asg).symm.trans hc)

#print axioms unsat_of_reduced_core

end CaseCNF
