/-
Uses the RUP term builder in Mathlib.Tactic.Sat.FromLRAT (Mario Carneiro,
Apache License 2.0). A fresh process references checked prefix declarations
instead of reconstructing their proof terms.
-/
import Mathlib.Tactic.Sat.FromLRAT

open Lean Elab Command Term

set_option maxHeartbeats 0
set_option maxRecDepth 50000

elab "rup_continue " n:ident prefixName:ident prefixLast:num beginAfter:num through:num
    cnf:term:max lrat:term:max :
    command =>
  liftTermElabM do
    let name := (← getCurrNamespace) ++ n.getId
    let prev ← realizeGlobalConstNoOverloadWithInfo prefixName
    let base := Lean.mkConst (prev ++ `cnf)
    let input ← unsafe evalTerm String (Lean.mkConst ``String) cnf
    let cert ← unsafe evalTerm String (Lean.mkConst ``String) lrat
    let .success _ (_, rows) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_, input.startPos⟩
      | throwError "CNF parser rejected input"
    let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, cert.startPos⟩
      | throwError "LRAT parser rejected input"
    let formula := Mathlib.Tactic.Sat.buildConj rows 0 rows.size
    let baseName := name ++ `cnf
    addDecl <| .defnDecl {
      name := baseName, levelParams := [], type := Lean.mkConst ``Sat.Fmla,
      value := base, hints := .regular 0, safety := .safe
    }
    let root := mkApp (Lean.mkConst ``Sat.Fmla.subsumes_self) base
    let mut db := (Mathlib.Tactic.Sat.buildClauses rows base 0 rows.size formula root default).2
    let mut pastCutoff := false
    for step in steps do
      match step with
      | .del ids => db := ids.foldl (·.erase ·) db
      | .add id lits hints =>
        let clause := Mathlib.Tactic.Sat.buildClause lits
        let numbered := Name.num (prev ++ `lemmas) id
        if !pastCutoff then
          if id == beginAfter.getNat then
            pastCutoff := true
          let checked := if id == prefixLast.getNat then prev else numbered
          db := db.insert id { lits, expr := clause, proof := Lean.mkConst checked }
        else
          let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints base clause
            | throwError "RUP proof construction failed at ID {id}"
          let ty := mkApp2 (Lean.mkConst ``Sat.Fmla.proof) base clause
          addDecl <| .thmDecl {
            name := numbered, levelParams := [], type := ty, value := proof
          }
          if id == through.getNat then
            addDecl <| .thmDecl {
              name, levelParams := [], type := ty, value := Lean.mkConst numbered
            }
            return
          db := db.insert id { lits, expr := clause, proof := Lean.mkConst numbered }
    throwError "endpoint ID {through.getNat} was not reached"
