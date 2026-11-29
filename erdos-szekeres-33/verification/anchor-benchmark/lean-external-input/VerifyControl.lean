import Certificate

open ES33.ExternalInput
open Std.Tactic.BVDecide.LRAT

/-- Replay an arbitrary control. The target-specific verifier uses
`VerifyCertificate.lean` and the additional content check. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [cnf, proof] =>
    let some d ← load cnf | throw (IO.userError "control DIMACS did not parse")
    let .ok actions := parseLRATProof (← IO.FS.readBinFile proof) |
      throw (IO.userError "control LRAT did not parse")
    match checkDocumentProof d actions with
    | .error e => throw (IO.userError e)
    | .ok false => throw (IO.userError "control LRAT proof rejected")
    | .ok true =>
      IO.println s!"VERIFIED CONTROL: {d.vars} variables, {d.rowCount} clauses"
      return 0
  | _ =>
    IO.eprintln "usage: lean --run VerifyControl.lean CONTROL.cnf PROOF.lrat"
    return 2
