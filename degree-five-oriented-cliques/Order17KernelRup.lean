/-
Uses Mathlib.Tactic.Sat.buildProofStep (Mario Carneiro) and the factored
driver pattern in euler-36-officers-disconnected/verification.
Each learned clause is a separate theorem checked by the Lean kernel.
-/
import Mathlib.Tactic.Sat.FromLRAT
import Std.Sat.CNF

open Lean Elab Command

namespace DegreeFiveOClique.Order17Replay

def toLiteral : Sat.Literal → Std.Sat.Literal Nat
  | .pos i => (i, true)
  | .neg i => (i, false)

private theorem clause_sat (asg : Nat → Bool) (c : Sat.Clause)
    (h : Std.Sat.CNF.Clause.eval asg ((c : List Sat.Literal).map toLiteral) = true) :
    Sat.Valuation.satisfies (fun i => asg i = true) c := by
  induction c using List.rec with
  | nil => contradiction
  | cons lit rest ih =>
    change Sat.Valuation.neg (fun i => asg i = true) lit → _
    intro hneg
    apply ih
    have hfalse : (asg (toLiteral lit).1 == (toLiteral lit).2) = false := by
      cases lit <;> simp_all [Sat.Valuation.neg, toLiteral]
    change ((asg (toLiteral lit).1 == (toLiteral lit).2) ||
      Std.Sat.CNF.Clause.eval asg (rest.map toLiteral)) = true at h
    simpa [hfalse] using h

/-- A formula context whose immediate subformulas are available without
reducing an append on a long list of clauses. -/
inductive FormulaTree
  | one (clause : Sat.Clause)
  | and (left right : FormulaTree)

def FormulaTree.holds (v : Sat.Valuation) : FormulaTree → Prop
  | .one c => v.satisfies c
  | .and l r => l.holds v ∧ r.holds v

def FormulaTree.proof (f : FormulaTree) (c : Sat.Clause) : Prop :=
  ∀ v, f.holds v → v.satisfies c

def FormulaTree.inherits (f g : FormulaTree) : Prop :=
  ∀ v, f.holds v → g.holds v

theorem FormulaTree.inherits_self (f : FormulaTree) : f.inherits f := fun _ h => h

theorem FormulaTree.inherits_left (f l r : FormulaTree) (h : f.inherits (.and l r)) :
    f.inherits l := fun v hv => (h v hv).1

theorem FormulaTree.inherits_right (f l r : FormulaTree) (h : f.inherits (.and l r)) :
    f.inherits r := fun v hv => (h v hv).2

theorem FormulaTree.proof_of_inherits (f : FormulaTree) (c : Sat.Clause)
    (h : f.inherits (.one c)) : f.proof c := h

def FormulaTree.cnf : FormulaTree → Std.Sat.CNF Nat
  | .one c => [(c : List Sat.Literal).map toLiteral]
  | .and l r => l.cnf ++ r.cnf

private theorem FormulaTree.holds_of_eval (f : FormulaTree) (asg : Nat → Bool)
    (h : f.cnf.Sat asg) : f.holds (fun i => asg i = true) := by
  induction f with
  | one c =>
    apply clause_sat
    exact List.all_eq_true.mp h _ (List.Mem.head _)
  | and l r hl hr =>
    change (l.cnf ++ r.cnf).eval asg = true at h
    rw [Std.Sat.CNF.eval_append, Bool.and_eq_true] at h
    exact ⟨hl h.1, hr h.2⟩

theorem FormulaTree.unsat (f : FormulaTree) (h : f.proof []) : f.cnf.Unsat := by
  intro asg
  apply eq_false_of_ne_true
  intro hs
  exact h _ (f.holds_of_eval asg hs)

private def toTree (e : Expr) : Expr := e.replace fun
  | .const ``Sat.Fmla.one _ => some (mkConst ``FormulaTree.one)
  | .const ``Sat.Fmla.and _ => some (mkConst ``FormulaTree.and)
  | _ => none

private def toTreeProof (e : Expr) : Expr := e.replace fun
  | .const ``Sat.Fmla.proof _ => some (mkConst ``FormulaTree.proof)
  | .const ``Sat.Valuation.satisfies_fmla _ => some (mkConst ``FormulaTree.holds)
  | _ => none

/-- Construct a proof for just the requested initial clause. The other
clauses remain under the shared balanced formula context. -/
private partial def inputProof (ctx tree proof : Expr) (start stop index : Nat) : Expr :=
  if stop - start ≤ 1 then
    mkApp3 (mkConst ``FormulaTree.proof_of_inherits) ctx tree.appArg! proof
  else
    let middle := start + (stop - start) / 2
    let left := tree.appFn!.appArg!
    let right := tree.appArg!
    if index < middle then
      let next := mkApp4 (mkConst ``FormulaTree.inherits_left) ctx left right proof
      inputProof ctx left next start middle index
    else
      let next := mkApp4 (mkConst ``FormulaTree.inherits_right) ctx left right proof
      inputProof ctx right next middle stop index

set_option maxHeartbeats 0 in
elab "factored_order17_rup " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command =>
  liftTermElabM do
    let cnf ← unsafe Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Term.evalTerm String (mkConst ``String) lrat
    let .success _ (_, arr) := Mathlib.Tactic.Sat.Parser.parseDimacs cnf.mkIterator
      | throwError "CNF parser rejected input"
    if arr.isEmpty then throwError "empty CNF"
    let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT lrat.mkIterator
      | throwError "LRAT parser rejected input"
    let name := (← getCurrNamespace) ++ n.getId
    let ctxName := name ++ `cnf
    let ctx := mkConst ctxName
    let ctxExpr := toTree (Mathlib.Tactic.Sat.buildConj arr 0 arr.size)
    addDecl <| .defnDecl {
      name := ctxName, levelParams := [], type := mkConst ``FormulaTree,
      value := ctxExpr, hints := .regular 0, safety := .safe
    }
    let root := mkApp (mkConst ``FormulaTree.inherits_self) ctx
    let mut db : Std.HashMap Nat Mathlib.Tactic.Sat.Clause := {}
    let mut deleted : Std.HashSet Nat := {}
    let mut additions := 0
    for step in steps do
      match step with
      | .del ids =>
        db := ids.foldl (·.erase ·) db
        deleted := ids.foldl (·.insert ·) deleted
      | .add id lits hints =>
        for hint in hints do
          let input := hint.natAbs
          if input ≤ arr.size && !db.contains input && !deleted.contains input then
            if input = 0 then throwError "zero input clause ID"
            let lits := arr[input - 1]!
            let expr := Mathlib.Tactic.Sat.buildClause lits
            let inputName := Name.num (name ++ `inputs) input
            addDecl <| .thmDecl {
              name := inputName, levelParams := [],
              type := mkApp2 (mkConst ``FormulaTree.proof) ctx expr,
              value := inputProof ctx ctxExpr root 0 arr.size (input - 1)
            }
            db := db.insert input { lits, expr, proof := mkConst inputName }
        let clause := Mathlib.Tactic.Sat.buildClause lits
        let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints ctx clause
          | throwError "RUP proof construction failed at clause {id}"
        let lemmaName := Name.num (name ++ `steps) id
        addDecl <| .thmDecl {
          name := lemmaName, levelParams := [],
          type := mkApp2 (mkConst ``FormulaTree.proof) ctx clause, value := toTreeProof proof
        }
        if lits.isEmpty then
          addDecl <| .thmDecl {
            name, levelParams := [],
            type := mkApp2 (mkConst ``Std.Sat.CNF.Unsat [Level.zero]) (mkConst ``Nat)
              (mkApp (mkConst ``FormulaTree.cnf) ctx),
            value := mkApp2 (mkConst ``FormulaTree.unsat) ctx (mkConst lemmaName)
          }
          return
        db := db.insert id { lits, expr := clause, proof := mkConst lemmaName }
        additions := additions + 1
        if additions % 1000 == 0 then
          IO.eprintln s!"{name}: checked {additions} RUP additions"
    throwError "no checked empty clause"

end DegreeFiveOClique.Order17Replay
