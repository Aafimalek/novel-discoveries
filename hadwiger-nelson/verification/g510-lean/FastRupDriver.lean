import Mathlib.Tactic.Sat.FromLRAT

open Lean Elab Command Term
open Mathlib.Tactic.Sat

namespace Euler.FastRup

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem unitComplement (v : Sat.Valuation) (l : Sat.Literal)
    (h : v.neg l → False) : v.neg l.negate := by
  cases l with
  | pos i => exact Classical.byContradiction h
  | neg i => exact h

private def proofOf (base clause : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Sat.Fmla.proof) base clause

private def readRows (input : Syntax) : TermElabM (Array (Array Int)) := do
  let bytes ← unsafe evalTerm String (Lean.mkConst ``String) input
  let .success _ (_, rows) := Parser.parseDimacs ⟨_, bytes.startPos⟩
    | throwError "CNF parser rejected input"
  return rows

private def readSteps (input : Syntax) : TermElabM (Array LRATStep) := do
  let bytes ← unsafe evalTerm String (Lean.mkConst ``String) input
  let .success _ steps := Parser.parseLRAT ⟨_, bytes.startPos⟩
    | throwError "LRAT parser rejected input"
  return steps

private def nodeName (root family : Name) (lo hi : Nat) : Name :=
  Name.num (Name.num (root ++ family) lo) hi

private def tileWidth : Nat := 32

private partial def defineTree (root : Name) (rows : Array (Array Int))
    (lo hi : Nat) : TermElabM Expr := do
  let value ← if hi - lo ≤ tileWidth then pure (buildConj rows lo hi) else do
    let mid := lo + (hi - lo) / 2
    let left ← defineTree root rows lo mid
    let right ← defineTree root rows mid hi
    pure (mkApp2 (Lean.mkConst ``Sat.Fmla.and) left right)
  let name := nodeName root `formula lo hi
  addDecl <| .defnDecl {
    name, levelParams := [], type := Lean.mkConst ``Sat.Fmla,
    value, hints := .regular 0, safety := .safe
  }
  return Lean.mkConst name

private partial def coverTree (root : Name) (base proof : Expr)
    (lo hi : Nat) : TermElabM Unit := do
  let node := Lean.mkConst (nodeName root `formula lo hi)
  let name := nodeName root `coverage lo hi
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp2 (Lean.mkConst ``Sat.Fmla.subsumes) base node,
    value := proof
  }
  if hi - lo > tileWidth then
    let mid := lo + (hi - lo) / 2
    let left := Lean.mkConst (nodeName root `formula lo mid)
    let right := Lean.mkConst (nodeName root `formula mid hi)
    let current := Lean.mkConst name
    coverTree root base (mkApp4 (Lean.mkConst ``Sat.Fmla.subsumes_left) base left right current) lo mid
    coverTree root base (mkApp4 (Lean.mkConst ``Sat.Fmla.subsumes_right) base left right current) mid hi

private partial def tiles (lo hi : Nat) : List (Nat × Nat) :=
  if hi - lo ≤ tileWidth then [(lo, hi)] else
    let mid := lo + (hi - lo) / 2
    tiles lo mid ++ tiles mid hi

elab "rup_core " name:ident input:term:max : command =>
  liftTermElabM do
    let rows ← readRows input
    let root := (← getCurrNamespace) ++ name.getId
    let value ← defineTree root rows 0 rows.size
    let name := root ++ `cnf
    addDecl <| .defnDecl {
      name, levelParams := [], type := Lean.mkConst ``Sat.Fmla,
      value, hints := .regular 0, safety := .safe
    }
    let base := Lean.mkConst name
    coverTree root base (mkApp (Lean.mkConst ``Sat.Fmla.subsumes_self) base) 0 rows.size

elab "rup_core_inputs " root:ident lo:num hi:num input:term:max : command =>
  liftTermElabM do
    let rows ← readRows input
    let root := root.getId
    let base := Lean.mkConst (root ++ `cnf)
    for (a, b) in tiles 0 rows.size do
      let start := max lo.getNat (a + 1)
      let stop := min (hi.getNat + 1) (b + 1)
      if start < stop then
        let covered := Lean.mkConst (nodeName root `coverage a b)
        let originals := (buildClauses rows base a b (buildConj rows a b) covered (a, {})).2
        for id in [start:stop] do
          let some clause := originals[id]? | throwError "unknown initial ID {id}"
          addDecl <| .thmDecl {
            name := Name.num (root ++ `inputs) id, levelParams := [],
            type := proofOf base clause.expr, value := clause.proof
          }

private def neg (v : Expr) (l : Int) : Expr :=
  mkApp2 (Lean.mkConst ``Sat.Valuation.neg) v (toExpr (Sat.Literal.ofInt l))

/-- Build a kernel term using one local let for each derived falsified literal.
The clause proofs are closed declaration references. -/
private def stepProof (base : Expr) (db : Std.HashMap Nat Clause)
    (target hints : Array Int) : Except String Expr := do
  let v := fun (depth : Nat) => mkBVar (depth + 1)
  let mut falsified : Std.HashMap Int Nat := {}
  let mut domains := #[]
  let mut units : Array (Expr × Expr) := #[]
  let mut depth := 0
  for lit in target do
    domains := domains.push (neg (v depth) lit)
    depth := depth + 1
    falsified := falsified.insert lit depth
  for hint in hints do
    if hint ≤ 0 then
      throw "nonpositive RUP hint"
    let some clause := db[hint.toNat]? | throw s!"unknown hint {hint}"
    let mut unit := none
    for lit in clause.lits do
      if !falsified.contains lit then
        if unit.isSome then
          throw s!"hint {hint} is neither unit nor conflicting"
        unit := some lit
    let inner := depth + if unit.isSome then 1 else 0
    let mut application := mkApp2 clause.proof (v inner) (mkBVar inner)
    for lit in clause.lits do
      let index := match falsified[lit]? with
        | some d => inner - d
        | none => 0
      application := mkApp application (mkBVar index)
    match unit with
    | none =>
      let body := units.foldr (fun (domain, value) acc => .letE `h domain value acc false) application
      let body := domains.foldr (mkLambda `h default) body
      let sat := mkApp2 (Lean.mkConst ``Sat.Valuation.satisfies_fmla) (mkBVar 0) base
      return mkLambda `v default (Lean.mkConst ``Sat.Valuation) (mkLambda `hv default sat body)
    | some lit =>
      let literal := toExpr (Sat.Literal.ofInt lit)
      let h := mkLambda `u default (neg (v depth) lit) application
      let value := mkApp3 (Lean.mkConst ``unitComplement) (v depth) literal h
      units := units.push (neg (v depth) (-lit), value)
      depth := depth + 1
      falsified := falsified.insert (-lit) depth
  throw "no conflicting RUP hint"

elab "rup_kernel_band " root:ident endpoint:ident input:term:max seeds:term:max trace:term:max :
    command =>
  liftTermElabM do
    let root := root.getId
    let base := Lean.mkConst (root ++ `cnf)
    let rows ← readRows input
    let mut db : Std.HashMap Nat Clause := {}
    for step in ← readSteps seeds do
      let .add id lits _ := step | throwError "unexpected deletion in seed"
      if 0 < id && id ≤ rows.size then
        unless rows[id - 1]! == lits do throwError "original seed mismatch at {id}"
      let family := if id ≤ rows.size then `inputs else `learned
      let proof := Lean.mkConst (Name.num (root ++ family) id)
      db := db.insert id { lits, expr := buildClause lits, proof }
    let mut last := none
    for step in ← readSteps trace do
      let .add id lits hints := step | throwError "unexpected deletion in band"
      let clause := buildClause lits
      let .ok proof := stepProof base db lits hints
        | throwError "RUP proof construction failed at ID {id}"
      let name := Name.num (root ++ `learned) id
      let ty := proofOf base clause
      addDecl <| .thmDecl { name, levelParams := [], type := ty, value := proof }
      db := db.insert id { lits, expr := clause, proof := Lean.mkConst name }
      last := some (name, ty)
    let some (name, ty) := last | throwError "empty replay band"
    addDecl <| .thmDecl {
      name := (← getCurrNamespace) ++ endpoint.getId, levelParams := [],
      type := ty, value := Lean.mkConst name
    }

end Euler.FastRup
