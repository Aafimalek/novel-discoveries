import QuartetReduction

open ES33.ExternalInput
open Std.Tactic.BVDecide.LRAT

def main (args : List String) : IO UInt32 := do
  let [path, cube, lrat] := args
    | IO.eprintln "usage: lean --run VerifyQuartetExclusion.lean TARGET CUBE_0010 LRAT_0010"; return 2
  let some parent ← loadTarget32 path
    | IO.eprintln "target is not the exact parsed formula"; return 1
  if !checkQuartetPacket parent then
    IO.eprintln "the target does not contain the packet at the designated ordered clause IDs"
    return 1
  let cubeBytes := (← IO.FS.readBinFile cube).data.toList
  let proofBytes ← IO.FS.readBinFile lrat
  match (parseLRATProof proofBytes).bind
      (checkParsedQuartetProof parent cubeBytes false false true false) with
  | .ok true => IO.println "Exact quartet packet and the 0010 LRAT were accepted"; return 0
  | .ok false => IO.eprintln "LRAT rejected"; return 1
  | .error e => IO.eprintln e; return 1
