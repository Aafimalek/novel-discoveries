import Order17Ledger

open DegreeFiveOClique.Census

/-- Keys used to locate the archived inputs. The proof for an index
always refers to programAt, independently of the exported key. -/
def main : IO Unit := do
  let out ← IO.getStdout
  for (j,i) in ledger.zipIdx do
    let key := s!"{j.s} {j.idx}"
    let line ← match j.leaf with
      | .unit => pure s!"unit {key}"
      | .base => pure s!"base {key}"
      | .strong => pure s!"strong {key}"
      | .surplus z =>
        match z.kind with
        | .pilot => pure s!"pilot {key} {z.flags}"
        | .final => pure s!"final {key} {z.flags}"
        | .cubes _ => throw (IO.userError "cube branch without pins")
      | .cube z c => do
        let cubes := archivedCubes j.s j.idx
        let k := cubes.idxOf c
        unless k < cubes.length do throw (IO.userError "unknown cube")
        pure s!"cube {key} {z.flags} {k}"
    out.putStrLn s!"{i} {line}"
