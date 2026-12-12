import Order17Indexed

open Lean Elab Command
open CaseCNF.RawCircuit DegreeFiveOClique.Order17Replay

namespace DegreeFiveOClique.Census

/-- A closed form of next_snapshot. Keeping the prefix behind a constant
makes the kernel's conversion check independent of its actual length. -/
theorem next_closed {xs : Program} {i next after : Nat} {names names' blocks fresh}
    (old : Snapshot xs i next names blocks) (hi : i < xs.length)
    (step : advance xs i ⟨next,names,blocks.flatten⟩ =
      ⟨after,names',fresh ++ blocks.flatten⟩) :
    Snapshot xs (i+1) after names' (fresh :: blocks) := by
  unfold Snapshot at *
  rw [cursor_succ hi,old,step]
  rfl

/-- Elaborate only the proposed equation. The kernel checks Eq.refl
against both sides, without first normalizing them in the elaborator. -/
elab "trace_refl " n:ident " : " t:term : command => liftTermElabM do
  let ty ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let some (_,_,rhs) := ty.eq? | throwError "expected a transition equation"
  let proof ← Meta.mkEqRefl rhs
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := ty, value := proof
  }

/-- Quote proposed output directly as lists. The transition equation
checks these data against the actual compiler, including variable IDs. -/
elab "trace_clauses " n:ident s:str : command => liftTermElabM do
  let cs : List (List (Nat × Bool)) := dimacsRows s.getString
  addDecl <| .defnDecl {
    name := (← getCurrNamespace) ++ n.getId, levelParams := [],
    type := mkApp (mkConst ``Std.Sat.CNF [0]) (mkConst ``Nat),
    value := toExpr cs, hints := .regular 0, safety := .safe
  }

#print axioms next_closed

end DegreeFiveOClique.Census
