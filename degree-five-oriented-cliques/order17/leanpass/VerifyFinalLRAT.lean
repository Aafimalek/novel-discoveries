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

end DegreeFiveOClique.Order17Replay

open DegreeFiveOClique.Order17Replay

def main (args : List String) : IO Unit := do
  let [cnfPath, proofPath] := args | throw (IO.userError "expected CNF and LRAT paths")
  let cnf ← IO.ofExcept (parseCNF (← IO.FS.readFile cnfPath))
  let proof ← IO.FS.Handle.mk proofPath .read
  let actions ← replay cnf proof
  IO.println s!"c VERIFIED ({cnf.length} clauses, {actions} LRAT actions)"
