import CubePartition

open ES33.ExternalInput
open Std.Tactic.BVDecide.LRAT

private def flag : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [target, cube, proof, a, b] := args |
    throw (IO.userError "usage: VerifyCubeProof.lean parent.cnf cube.cnf proof.lrat bit-1 bit-2")
  let some first := flag a | throw (IO.userError "bit-1 must be 0 or 1")
  let some second := flag b | throw (IO.userError "bit-2 must be 0 or 1")
  let some parent ← loadTarget32 target | throw (IO.userError "canonical parent rejected")
  let bytes ← IO.FS.readBinFile cube
  let .ok actions := parseLRATProof (← IO.FS.readBinFile proof) |
    throw (IO.userError "cube LRAT did not parse")
  match checkParsedCubeProof parent bytes.data.toList first second actions with
  | .error e => throw (IO.userError e)
  | .ok false => throw (IO.userError "cube LRAT proof rejected")
  | .ok true =>
    IO.println s!"VERIFIED CUBE {a},{b}"
    return 0
