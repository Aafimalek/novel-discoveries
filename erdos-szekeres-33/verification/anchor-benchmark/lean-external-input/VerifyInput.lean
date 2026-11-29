import TargetInput

open ES33.ExternalInput

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match ← loadTarget32 path with
    | none =>
      IO.eprintln "REJECTED: malformed canonical DIMACS or target content mismatch"
      return 1
    | some d =>
      IO.println s!"MATCHED: p cnf {d.vars} {d.rowCount}; every ordered signed literal"
      return 0
  | _ =>
    IO.eprintln "usage: lean --run VerifyInput.lean TARGET.cnf"
    return 2
