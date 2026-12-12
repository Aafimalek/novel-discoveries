import Order17StrongCNF
import Order17Plans

open DegreeFiveOClique.Census
open CaseCNF.RawCircuit

private def emit (out : IO.FS.Stream) (program : List (Signal Input)) : IO Unit := do
  let state := (requireAll program start).2
  let cnf := state.reversed.reverse
  out.putStrLn s!"p cnf {state.next} {cnf.length}"
  for c in cnf do
    let nums := c.map fun (n,b) => (if b then "" else "-") ++ toString (n+1)
    out.putStrLn (String.intercalate " " (nums ++ ["0"]))

def main : IO Unit := do
  let out ← IO.getStdout
  for s in [1,2] do
    for idx in [: (plans s).size] do
      let some row := (table s)[idx]? | throw (IO.userError s!"unknown row {s} {idx}")
      if let some .strong := (plans s)[idx]? then
        emit out (strongProgram s row)
