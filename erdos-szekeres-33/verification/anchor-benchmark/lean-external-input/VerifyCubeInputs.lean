import CubePartition

open ES33.ExternalInput

def main (args : List String) : IO UInt32 := do
  let [target, p00, p01, p10, p11] := args |
    throw <| IO.userError "usage: VerifyCubeInputs.lean parent.cnf cube-0.cnf cube-1.cnf cube-2.cnf cube-3.cnf"
  let some parent ← loadTarget32 ⟨target⟩ |
    throw <| IO.userError "canonical parent rejected"
  for (file, a, b) in [(p00, false, false), (p01, false, true), (p10, true, false), (p11, true, true)] do
    let some cube ← load ⟨file⟩ | throw <| IO.userError s!"cannot parse {file}"
    unless isCube parent cube a b do
      throw <| IO.userError s!"cube {a},{b} does not match parent: {file}"
    IO.println s!"accepted exact cube {a},{b} with {cube.rowCount} rows"
  return 0
