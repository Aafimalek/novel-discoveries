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

def toCNF (f : Sat.Fmla) : Std.Sat.CNF Nat := f.map (List.map toLiteral)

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

theorem cnf_unsat (f : Sat.Fmla) (h : f.proof []) : (toCNF f).Unsat := by
  intro asg
  apply eq_false_of_ne_true
  intro he
  apply h (fun i => asg i = true)
  constructor
  intro c hc
  apply clause_sat
  exact List.all_eq_true.mp he _ (List.mem_map_of_mem hc)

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
    let ctxExpr := Mathlib.Tactic.Sat.buildConj arr 0 arr.size
    addDecl <| .defnDecl {
      name := ctxName, levelParams := [], type := mkConst ``Sat.Fmla,
      value := ctxExpr, hints := .regular 0, safety := .safe
    }
    let root := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
    let mut db := (Mathlib.Tactic.Sat.buildClauses arr ctx 0 arr.size ctxExpr root (0, {})).2
    for step in steps do
      match step with
      | .del ids => db := ids.foldl (·.erase ·) db
      | .add id lits hints =>
        let clause := Mathlib.Tactic.Sat.buildClause lits
        let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints ctx clause
          | throwError "RUP proof construction failed at clause {id}"
        let lemmaName := Name.num (name ++ `steps) id
        addDecl <| .thmDecl {
          name := lemmaName, levelParams := [],
          type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx clause, value := proof
        }
        if lits.isEmpty then
          addDecl <| .thmDecl {
            name, levelParams := [],
            type := mkApp2 (mkConst ``Std.Sat.CNF.Unsat [Level.zero]) (mkConst ``Nat)
              (mkApp (mkConst ``toCNF) ctx),
            value := mkApp2 (mkConst ``cnf_unsat) ctx (mkConst lemmaName)
          }
          return
        db := db.insert id { lits, expr := clause, proof := mkConst lemmaName }
    throwError "no checked empty clause"

end DegreeFiveOClique.Order17Replay
