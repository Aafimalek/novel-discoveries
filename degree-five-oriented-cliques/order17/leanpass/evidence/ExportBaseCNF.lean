import Order17BaseCNF

open DegreeFiveOClique.Census
open CaseCNF.RawCircuit

private def emit (out : IO.FS.Stream) (s idx : Nat) : IO Unit := do
  let some row := (table s)[idx]? | throw (IO.userError s!"unknown row {s} {idx}")
  let state := (requireAll (baseAssertions rawOps s row) start).2
  let cnf := state.reversed.reverse
  out.putStrLn s!"p cnf {state.next} {cnf.length}"
  for c in cnf do
    let nums := c.map fun (n,b) => (if b then "" else "-") ++ toString (n+1)
    out.putStrLn (String.intercalate " " (nums ++ ["0"]))

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  match args with
  | [] => for s in [1,2] do
            for idx in [: (table s).size] do emit out s idx
  | [a,i] =>
    let some s := a.toNat? | throw (IO.userError "invalid side")
    let some idx := i.toNat? | throw (IO.userError "invalid row")
    unless s = 1 || s = 2 do throw (IO.userError "side must be 1 or 2")
    emit out s idx
  | _ => throw (IO.userError "expected no arguments or a side and row")
