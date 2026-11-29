/-
Adapted from EulerBatch.FactoredDriver and the RUP term builder in
Mathlib.Tactic.Sat.FromLRAT (Mario Carneiro, Apache License 2.0).
Each addition is an ordinary kernel declaration over the same input formula.
-/
import Mathlib.Tactic.Sat.FromLRAT

open Lean Elab Command Term

set_option maxHeartbeats 0
set_option maxRecDepth 50000

elab "rup_through " n:ident through:num cnf:term:max lrat:term:max : command =>
  liftTermElabM do
    let ns ← getCurrNamespace
    let cnf ← unsafe evalTerm String (Lean.mkConst ``String) cnf
    let cert ← unsafe evalTerm String (Lean.mkConst ``String) lrat
    let .success _ (_, arr) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_, cnf.startPos⟩
      | throwError "CNF parser rejected input"
    let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, cert.startPos⟩
      | throwError "LRAT parser rejected input"
    let endpoint := through.getNat
    let name := ns ++ n.getId
    let ctxName := name ++ `cnf
    let ctx := Lean.mkConst ctxName
    let formula := Mathlib.Tactic.Sat.buildConj arr 0 arr.size
    addDecl <| .defnDecl {
      name := ctxName, levelParams := [], type := Lean.mkConst ``Sat.Fmla,
      value := formula, hints := .regular 0, safety := .safe
    }
    let root := mkApp (Lean.mkConst ``Sat.Fmla.subsumes_self) ctx
    let mut db := (Mathlib.Tactic.Sat.buildClauses arr ctx 0 arr.size formula root default).2
    for step in steps do
      match step with
      | .del ds => db := ds.foldl (·.erase ·) db
      | .add i lits hints =>
        let clause := Mathlib.Tactic.Sat.buildClause lits
        let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints ctx clause
          | throwError "RUP proof construction failed at ID {i}"
        let id := if i == endpoint then name else Name.num (name ++ `lemmas) i
        addDecl <| .thmDecl {
          name := id, levelParams := [], type := mkApp2 (Lean.mkConst ``Sat.Fmla.proof) ctx clause,
          value := proof
        }
        if i == endpoint then
          return
        if lits.isEmpty then
          throwError "reached the empty clause before endpoint ID {endpoint}"
        db := db.insert i { lits, expr := clause, proof := Lean.mkConst id }
    throwError "endpoint ID {endpoint} was not reached"
