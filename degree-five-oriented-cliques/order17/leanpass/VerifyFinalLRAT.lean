import Std.Data.HashMap
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat
open Std.Tactic.BVDecide

namespace DegreeFiveOClique.Order17Replay

private def fields (line : String) : List String :=
  (line.trim.splitOn " ").filter (· != "")

/-- Parse the one-clause-per-line DIMACS produced by the order-17 generators.
The Lean LRAT checker expects a zero-based CNF and one-based proof literals. -/
def parseCNF (input : String) : Except String (CNF Nat) := do
  let header :: lines := (input.splitOn "\n").filter (fun line => !(fields line).isEmpty)
    | throw "missing DIMACS header"
  let ["p", "cnf", variables, count] := fields header | throw "invalid DIMACS header"
  let some variables := variables.toNat? | throw "invalid variable count"
  let some count := count.toNat? | throw "invalid clause count"
  if lines.length != count then
    throw "DIMACS header and actual clause count differ"
  lines.mapM fun line => do
    let "0" :: literals := (fields line).reverse | throw "missing clause terminator"
    literals.reverse.mapM fun token => do
      let some literal := token.toInt? | throw s!"invalid literal {token}"
      let atom := literal.natAbs
      if atom = 0 || atom > variables then
        throw s!"literal {literal} outside the header's variable range"
      return (atom - 1, literal > 0)

private def clauseIndex (original : Nat) (indices : Std.HashMap Nat Nat)
    (id : Nat) : Except String Nat :=
  if id = 0 then
    .error "LRAT references clause zero"
  else if id ≤ original then
    .ok id
  else
    match indices[id]? with
    | some dense => .ok dense
    | none => .error s!"LRAT references unknown clause {id}"

open LRAT.Internal in
/-- Replay the archived text proofs one action at a time. The underlying
propagation and deletion operations are the ones used by `LRAT.check`. -/
def replay (cnf : CNF Nat) (proof : IO.FS.Handle) : IO Nat := do
  let original := cnf.length
  let bound := cnf.numLiterals + 1
  let mut formula : DefaultFormula bound := CNF.convertLRAT cnf
  if formula.clauses.size != original + 1 then
    throw (IO.userError "LRAT conversion changed the original clause numbering")
  let mut indices : Std.HashMap Nat Nat := {}
  let mut checked := 0
  repeat
    let line ← proof.getLine
    if line.isEmpty then
      throw (IO.userError "LRAT has no empty clause")
    let action ← IO.ofExcept <|
      (LRAT.Parser.Text.parseAction <* LRAT.Parser.Text.skipNewline <*
        Std.Internal.Parsec.eof).run line.toUTF8
    let resolve := clauseIndex original indices
    checked := checked + 1
    match action with
    | .del ids =>
      formula := DefaultFormula.delete formula (← IO.ofExcept (ids.mapM resolve))
    | .addEmpty _ hints =>
      let (_, ok) := DefaultFormula.performRupAdd formula Clause.empty
        (← IO.ofExcept (hints.mapM resolve))
      if !ok then throw (IO.userError "Lean checker rejected the empty clause")
      return checked
    | .addRup id clause hints =>
      if id ≤ original || indices.contains id then
        throw (IO.userError s!"duplicate LRAT addition {id}")
      let next := formula.clauses.size
      let some (.addRup _ c _) := intActionToDefaultClauseAction bound (.addRup id clause hints)
        | throw (IO.userError s!"invalid RUP clause {id}")
      let (updated, ok) := DefaultFormula.performRupAdd formula c
        (← IO.ofExcept (hints.mapM resolve))
      if !ok then throw (IO.userError s!"Lean checker rejected RUP clause {id}")
      formula := updated
      indices := indices.insert id next
    | .addRat .. =>
      throw (IO.userError "order-17 archive was expected to contain only RUP additions")
  throw (IO.userError "LRAT has no empty clause")

/-- Check a pure RUP step using only the target and its numbered antecedents.
A sparse assignment avoids copying a dense array of all CNF variables per hint. -/
private def checkRup (db : Std.HashMap Nat (CNF.Clause Nat)) (target : CNF.Clause Nat)
    (hints : Array Nat) : Bool := Id.run do
  let mut values : Std.HashMap Nat Bool := {}
  for (v, sign) in target do
    if values[v]? == some sign then return true
    values := values.insert v (!sign)
  for id in hints do
    let some clause := db[id]? | return false
    let mut unit : Option (Std.Sat.Literal Nat) := none
    let mut conflict := true
    for l@(v, sign) in clause do
      match values[v]? with
      | some value =>
        if value == sign then
          return false
      | none =>
        if unit.isSome && unit != some l then return false
        unit := some l
        conflict := false
    if conflict then return true
    let some (v, sign) := unit | return false
    values := values.insert v sign
  return false

/-- Replay the original clause IDs using sparse RUP propagation. -/
def replaySparse (cnf : CNF Nat) (proof : IO.FS.Handle) : IO Nat := do
  let bound := cnf.numLiterals
  let mut db : Std.HashMap Nat (CNF.Clause Nat) := {}
  let mut last := 0
  for c in cnf do
    last := last + 1
    db := db.insert last c
  let mut checked := 0
  repeat
    let line ← proof.getLine
    if line.isEmpty then
      throw (IO.userError "LRAT has no empty clause")
    let action ← IO.ofExcept <|
      (LRAT.Parser.Text.parseAction <* LRAT.Parser.Text.skipNewline <*
        Std.Internal.Parsec.eof).run line.toUTF8
    checked := checked + 1
    match action with
    | .del ids =>
      db := ids.foldl (fun db id => db.erase id) db
    | .addEmpty id hints =>
      if id ≤ last || !checkRup db [] hints then
        throw (IO.userError s!"sparse RUP checker rejected empty clause {id}")
      return checked
    | .addRup id clause hints =>
      if id ≤ last || clause.any (fun l => l.natAbs == 0 || l.natAbs > bound) then
        throw (IO.userError s!"invalid RUP clause {id}")
      let c := clause.toList.map fun l => (l.natAbs - 1, decide (l > 0))
      if !checkRup db c hints then
        throw (IO.userError s!"sparse RUP checker rejected clause {id}")
      db := db.insert id c
      last := id
    | .addRat .. =>
      throw (IO.userError "order-17 archive was expected to contain only RUP additions")
  throw (IO.userError "LRAT has no empty clause")

end DegreeFiveOClique.Order17Replay

open DegreeFiveOClique.Order17Replay

def main (args : List String) : IO Unit := do
  let (sparse, args) := match args with
    | "--sparse" :: rest => (true, rest)
    | _ => (false, args)
  let [cnfPath, proofPath] := args | throw (IO.userError "expected CNF and LRAT paths")
  let cnf ← IO.ofExcept (parseCNF (← IO.FS.readFile cnfPath))
  let proof ← IO.FS.Handle.mk proofPath .read
  let actions ← if sparse then replaySparse cnf proof else replay cnf proof
  IO.println s!"c VERIFIED ({cnf.length} clauses, {actions} LRAT actions)"
