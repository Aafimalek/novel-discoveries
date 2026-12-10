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

/-- A path contains one direction per branch. An input proof stores only
these directions and its clause, even for a large initial formula. -/
def FormulaTree.lookup : FormulaTree → List Bool → Option Sat.Clause
  | .one c, [] => some c
  | .and l _, false :: rest => l.lookup rest
  | .and _ r, true :: rest => r.lookup rest
  | _, _ => none

theorem FormulaTree.proofAt (f : FormulaTree) (path : List Bool) (c : Sat.Clause)
    (h : f.lookup path = some c) : f.proof c := by
  intro v hv
  induction f generalizing path with
  | one a =>
    cases path with
    | nil =>
      obtain rfl : a = c := Option.some.inj h
      exact hv
    | cons => contradiction
  | and l r hl hr =>
    cases path with
    | nil => contradiction
    | cons dir rest =>
      cases dir with
      | false => exact hl rest h hv.1
      | true => exact hr rest h hv.2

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

private partial def inputPath (start stop index : Nat) : List Bool :=
  if stop - start ≤ 1 then []
  else
    let middle := start + (stop - start) / 2
    if index < middle then false :: inputPath start middle index
    else true :: inputPath middle stop index

private def checkBlock (n : Syntax) (cnf lrat : Term) (first : Nat) (stop : Option Nat) :
    CommandElabM Unit := liftTermElabM do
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
    if first = 0 then
      let ctxExpr := toTree (Mathlib.Tactic.Sat.buildConj arr 0 arr.size)
      addDecl <| .defnDecl {
        name := ctxName, levelParams := [], type := mkConst ``FormulaTree,
        value := ctxExpr, hints := .regular 0, safety := .safe
      }
    else unless (← getEnv).contains ctxName do
      throwError "missing imported formula for {name}"

    let mut db : Std.HashMap Nat Mathlib.Tactic.Sat.Clause := {}
    let mut deleted : Std.HashSet Nat := {}
    let mut additions := 0
    for step in steps do
      match step with
      | .del ids =>
        db := ids.foldl (·.erase ·) db
        deleted := ids.foldl (·.insert ·) deleted
      | .add id lits hints =>
        if additions < first then
          let lemmaName := Name.num (name ++ `steps) id
          db := db.insert id { lits, expr := Mathlib.Tactic.Sat.buildClause lits, proof := mkConst lemmaName }
          additions := additions + 1
          continue
        for hint in hints do
          let input := hint.natAbs
          if input ≤ arr.size && !db.contains input && !deleted.contains input then
            if input = 0 then throwError "zero input clause ID"
            let lits := arr[input - 1]!
            let expr := Mathlib.Tactic.Sat.buildClause lits
            let inputName := Name.num (name ++ `inputs) input
            unless (← getEnv).contains inputName do
              addDecl <| .thmDecl {
                name := inputName, levelParams := [],
                type := mkApp2 (mkConst ``FormulaTree.proof) ctx expr,
                value := mkApp4 (mkConst ``FormulaTree.proofAt) ctx
                  (toExpr (inputPath 0 arr.size (input - 1))) expr
                  (← Meta.mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Sat.Clause) expr))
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
        if stop == some additions then return
        if additions % 1000 == 0 then
          IO.eprintln s!"{name}: checked {additions} RUP additions"
    throwError "no checked empty clause"

elab "factored_order17_rup " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command =>
  checkBlock n cnf lrat 0 none

/-- Check a half-open interval of RUP additions. The earlier modules
provide opaque declarations for prior steps, which the kernel checks
at each use. The final block must supply the checked empty clause. -/
elab "factored_order17_block " n:ident ppSpace first:num ppSpace stop:num
    ppSpace cnf:term:max ppSpace lrat:term:max : command =>
  checkBlock n cnf lrat first.getNat (some stop.getNat)

end DegreeFiveOClique.Order17Replay
