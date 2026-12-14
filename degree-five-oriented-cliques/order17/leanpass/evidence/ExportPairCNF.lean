import Order17PairCNF

open DegreeFiveOClique.PairCNF

/-- Print the exact signed DIMACS for the base pair block. -/
def main : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn s!"p cnf {symbols.length} {basePairs.length}"
  for clause in basePairs do
    let tokens := clause.map fun (id, positive) =>
      (if positive then "" else "-") ++ toString (id + 1)
    stdout.putStrLn (String.intercalate " " (tokens ++ ["0"]))
