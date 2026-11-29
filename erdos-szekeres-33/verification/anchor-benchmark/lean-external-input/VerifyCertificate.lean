import Certificate

open ES33.ExternalInput

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnf, proof] =>
    match ← verifyCertificate32 cnf proof with
    | .error e =>
      IO.eprintln e
      return 2
    | .ok false =>
      IO.eprintln "LRAT proof rejected"
      return 1
    | .ok true =>
      IO.println "VERIFIED: LRAT proof for the exact matched target rows"
      return 0
  | _ =>
    IO.eprintln "usage: lean --run VerifyCertificate.lean TARGET.cnf PROOF.lrat"
    return 2
