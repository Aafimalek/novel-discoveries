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

/-- Decode one normalized DIMACS body line. Raw replay validates the
header, terminators and signed tokens before constructing a context. -/
def dimacsClause (line : String) : Sat.Clause :=
  let step (st : Nat × Bool × List Sat.Literal) (c : Char) :=
    match c with
    | ' ' =>
      let (n,neg,rev) := st
      (0, false, if n = 0 then rev else (if neg then Sat.Literal.neg (n-1) else .pos (n-1)) :: rev)
    | '-' => (st.1, true, st.2.2)
    | _ => (10 * st.1 + (c.toNat - '0'.toNat), st.2)
  ((line.data.foldl step (0, false, [])).2.2).reverse

def dimacsRows (body : String) : Std.Sat.CNF Nat :=
  ((body.splitOn "\n").filter (· != "")).map fun line =>
    (dimacsClause line : List Sat.Literal).map toLiteral

/-- A formula context whose immediate subformulas are available without
reducing an append on a long list of clauses. -/
inductive FormulaTree
  | one (clause : Sat.Clause)
  | source (before line after : String)
  | and (left right : FormulaTree)

def FormulaTree.holds (v : Sat.Valuation) : FormulaTree → Prop
  | .one c => v.satisfies c
  | .source _ line _ => v.satisfies (dimacsClause line)
  | .and l r => l.holds v ∧ r.holds v

def FormulaTree.proof (f : FormulaTree) (c : Sat.Clause) : Prop :=
  ∀ v, f.holds v → v.satisfies c

/-- A path contains one direction per branch. An input proof stores only
these directions and its clause, even for a large initial formula. -/
def FormulaTree.lookup : FormulaTree → List Bool → Option Sat.Clause
  | .one c, [] => some c
  | .source _ line _, [] => some (dimacsClause line)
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
  | source before line after =>
    cases path with
    | nil =>
      obtain rfl : dimacsClause line = c := Option.some.inj h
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
  | .source before line after => dimacsRows before ++
      [(dimacsClause line : List Sat.Literal).map toLiteral] ++ dimacsRows after
  | .and l r => l.cnf ++ r.cnf

private theorem FormulaTree.holds_of_eval (f : FormulaTree) (asg : Nat → Bool)
    (h : f.cnf.Sat asg) : f.holds (fun i => asg i = true) := by
  induction f with
  | one c =>
    apply clause_sat
    exact List.all_eq_true.mp h _ (List.Mem.head _)
  | source before line after =>
    apply clause_sat
    change ((_ ++ [_]) ++ _ : Std.Sat.CNF Nat).eval asg = true at h
    simp only [Std.Sat.CNF.eval_append, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1.2 _ (List.Mem.head _)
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

private partial def pairLeaves (leaves : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then leaves[lo]!
  else
    let mid := lo + (hi - lo) / 2
    mkApp2 (mkConst ``FormulaTree.and) (pairLeaves leaves lo mid) (pairLeaves leaves mid hi)

/-- Keep every body line of the original DIMACS in clause order. For a
referenced input the kernel reduces its individual source line during
RUP replay. The intervening rows stay in the resulting full formula. -/
private def rawContext (raw ids : String) (compact : Array (Array Int)) : TermElabM Expr := do
  let lines := (raw.trimRight.splitOn "\n").toArray
  let ["p","cnf",bound,count] := lines[0]!.splitOn " " | throwError "invalid raw header"
  let some bound := bound.toNat? | throwError "invalid DIMACS variable bound"
  for line in lines.extract 1 lines.size do
    let tokens := line.splitOn " "
    unless tokens.getLast? == some "0" && tokens.dropLast.all (fun t =>
      t.toInt?.any (fun i => i != 0 && i.natAbs ≤ bound)) do
      throwError "invalid raw DIMACS clause"
  unless count.toNat? == some (lines.size - 1) do throwError "raw row count mismatch"
  let ids := (ids.splitOn "\n").filter (· != "")
  unless ids.length = compact.size do throwError "incorrect number of raw source IDs"
  let mut prev := 0
  let mut leaves := #[]
  for (key, clause) in ids.zip compact.toList do
    let some id := key.toNat? | throwError "invalid source ID"
    unless prev < id && id < lines.size do throwError "out-of-order raw source ID {id}"
    let line := lines[id]!
    unless line == String.intercalate " " ((clause.toList.map toString) ++ ["0"]) do
      throwError "raw input differs at clause {id}"
    let before := String.intercalate "\n" (lines.extract (prev+1) id).toList
    let after := if leaves.size + 1 = compact.size then
      String.intercalate "\n" (lines.extract (id+1) lines.size).toList else ""
    leaves := leaves.push (mkApp3 (mkConst ``FormulaTree.source)
      (toExpr before) (toExpr line) (toExpr after))
    prev := id
  return pairLeaves leaves 0 leaves.size

private def checkBlock (n : Syntax) (cnf lrat : Term) (first : Nat) (stop : Option Nat)
    (source : Option (Term × Term) := none) :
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
      let ctxExpr ← match source with
        | none => pure (toTree (Mathlib.Tactic.Sat.buildConj arr 0 arr.size))
        | some (raw, ids) => do
          let raw ← unsafe Term.evalTerm String (mkConst ``String) raw
          let ids ← unsafe Term.evalTerm String (mkConst ``String) ids
          rawContext raw ids arr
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

/-- Start a blocked proof against all original DIMACS rows. Subsequent
blocks import this context and use the ordinary block command. -/
elab "factored_order17_raw " n:ident ppSpace stop:num ppSpace cnf:term:max ppSpace lrat:term:max
    ppSpace raw:term:max ppSpace ids:term:max : command =>
  checkBlock n cnf lrat 0 (some stop.getNat) (some (raw,ids))

end DegreeFiveOClique.Order17Replay
