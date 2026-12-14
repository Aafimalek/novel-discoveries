import OrGate
import Lean.Elab.Tactic.Omega

open Std.Sat

namespace CaseCNF

/-- Each entry consumes one variable number. A missing gate denotes a primary input. -/
abbrev Netlist := List (Option (CNF.Clause Nat))

/-- Every input to a gate is assigned before its output. -/
def WellFormed (next : Nat) : Netlist → Prop
  | [] => True
  | none :: rest => WellFormed (next + 1) rest
  | some xs :: rest => (∀ l ∈ xs, l.1 < next) ∧ WellFormed (next + 1) rest

/-- Evaluate the gates in the order in which the encoder allocated them. -/
def interpret (next : Nat) (asg : Nat → Bool) : Netlist → Nat → Bool
  | [] => asg
  | none :: rest => interpret (next + 1) asg rest
  | some xs :: rest =>
    interpret (next + 1) (fun v => if v = next then xs.eval asg else asg v) rest

/-- The defining clauses of the netlist, in allocation order. -/
def clauses (next : Nat) : Netlist → CNF Nat
  | [] => []
  | none :: rest => clauses (next + 1) rest
  | some xs :: rest => orGate next xs ++ clauses (next + 1) rest

theorem interpret_preserves (net : Netlist) (next v : Nat) (asg : Nat → Bool)
    (hv : v < next) : interpret next asg net v = asg v := by
  induction net generalizing next asg with
  | nil => rfl
  | cons entry rest ih =>
    obtain _ | xs := entry
    · exact ih (next + 1) asg (by omega)
    · rw [interpret, ih (next + 1) _ (by omega)]
      simp [show v ≠ next by omega]

/-- Any input assignment extends to a satisfying assignment of the gate clauses. -/
theorem clauses_sat (net : Netlist) (next : Nat) (asg : Nat → Bool)
    (h : WellFormed next net) : (clauses next net).Sat (interpret next asg net) := by
  induction net generalizing next asg with
  | nil => rfl
  | cons entry rest ih =>
    obtain _ | xs := entry
    · exact ih (next + 1) asg h
    · obtain ⟨hxs, hr⟩ := h
      let extended : Nat → Bool := fun v => if v = next then xs.eval asg else asg v
      let final := interpret (next + 1) extended rest
      change (orGate next xs ++ clauses (next + 1) rest).eval final = true
      have hnext : final next = xs.eval asg := by
        change interpret (next + 1) extended rest next = _
        rw [interpret_preserves rest (next + 1) next extended (by omega)]
        simp [extended]
      have heval : xs.eval final = xs.eval asg := by
        apply CNF.Clause.eval_congr
        intro v hv
        have hv' : v < next := by
          rcases hv with hm | hm
          · exact hxs (v, false) hm
          · exact hxs (v, true) hm
        change interpret (next + 1) extended rest v = _
        rw [interpret_preserves rest (next + 1) v extended (by omega)]
        simp [extended, show v ≠ next by omega]
      rw [CNF.eval_append, orGate_sat final next xs (hnext.trans heval.symm)]
      exact ih (next + 1) extended hr

/-- Refuting the encoded circuit and its asserted outputs rules out every
input for which those outputs hold. -/
theorem outputs_impossible (net : Netlist) (next : Nat) (asg : Nat → Bool)
    (outputs : CNF Nat) (h : WellFormed next net)
    (href : (clauses next net ++ outputs).Unsat) :
    ¬ outputs.Sat (interpret next asg net) := by
  intro houtputs
  have hgate := clauses_sat net next asg h
  have hc := href (interpret next asg net)
  rw [CNF.eval_append, hgate, houtputs] at hc
  contradiction

/-- The threshold recurrence used for unit-weight pseudo-Boolean constraints.
The alternatives are meeting the threshold without the current input,
or meeting the preceding threshold with that input set. -/
def reaches : List Bool → Nat → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | b :: rest, k + 1 => reaches rest (k + 1) || (reaches rest k && b)

theorem reaches_correct (inputs : List Bool) (k : Nat) :
    reaches inputs k = true ↔ k ≤ inputs.countP id := by
  induction inputs generalizing k with
  | nil => cases k <;> simp [reaches]
  | cons b rest ih =>
    cases k with
    | zero => simp [reaches]
    | succ k =>
      cases b <;> simp [reaches, List.countP_cons, ih] <;> omega

theorem reaches_exact (inputs : List Bool) (k : Nat) :
    (reaches inputs k && !reaches inputs (k + 1)) = true ↔ inputs.countP id = k := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, reaches_correct]
  omega

#print axioms clauses_sat
#print axioms outputs_impossible
#print axioms reaches_correct
#print axioms reaches_exact

end CaseCNF
