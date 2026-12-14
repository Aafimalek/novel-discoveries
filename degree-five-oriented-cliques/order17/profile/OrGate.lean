import Std.Sat.CNF

open Std.Sat

namespace CaseCNF

/-- Tseitin clauses for a fresh variable representing a disjunction.
The other Boolean and cardinality operators reduce to these OR gates
and signed literals in the Python encoder. -/
def orGate (o : Nat) (xs : CNF.Clause Nat) : CNF Nat :=
  (xs.map (fun x => [(o,true),(x.1,!x.2)])) ++ [[(o,false)] ++ xs]

theorem orGate_sat (asg : Nat → Bool) (o : Nat) (xs : CNF.Clause Nat)
    (h : asg o = xs.eval asg) : (orGate o xs).eval asg = true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [orGate, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨⟨v,b⟩,hm,rfl⟩ | rfl
  · by_cases he : asg v = b
    · have hx : xs.eval asg = true := by
        apply List.any_eq_true.mpr
        exact ⟨(v,b),hm,by simp [he]⟩
      simp [h,hx]
    · cases b <;> cases hv : asg v <;>
        simp_all [CNF.Clause.eval]
  · change ((asg o == false) || xs.eval asg) = true
    rw [← h]
    cases asg o <;> rfl

#print axioms orGate_sat

end CaseCNF
