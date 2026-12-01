import TwoGroupsCNF

/-!
# DIMACS rendering of the eight hard clause lists

Run `lean DumpHardCNF.lean` with `HARD_CNF_OUT` set to an output directory.  Each `#eval`
writes the DIMACS rendering of one clause list that a field of `HardRefutations` is stated on:
header `p cnf V C`, with `V` the largest variable occurring and `C` the list length, then one
line per clause, literals in list order separated by single spaces, ending in `0`.
-/

open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

def renderClause (c : List ℤ) : String :=
  c.foldl (fun s l => s ++ toString l ++ " ") "" ++ "0\n"

def renderDimacs (F : List (List ℤ)) : String :=
  let nv := F.foldl (fun m c => c.foldl (fun m l => max m l.natAbs) m) 0
  F.foldl (fun s c => s ++ renderClause c) s!"p cnf {nv} {F.length}\n"

def dumpCNF (name : String) (F : List (List ℤ)) : IO Unit := do
  let dir ← IO.getEnv "HARD_CNF_OUT"
  let some dir := dir | throw (IO.userError "HARD_CNF_OUT is not set")
  IO.FS.writeFile s!"{dir}/{name}.cnf" (renderDimacs F)
  IO.println s!"{name}: {F.length} clauses"

#eval dumpCNF "high-double-same" (highCNF .same)
#eval dumpCNF "high-double-cross1" (highCNF .cross1)
#eval dumpCNF "high-double-cross2" (highCNF .cross2)
#eval dumpCNF "low-double-same.0" (lowCNF .same .zero)
#eval dumpCNF "low-double-cross1.0" (lowCNF .cross1 .zero)
#eval dumpCNF "low-double-cross2.0" (lowCNF .cross2 .zero)
#eval dumpCNF "one" oneCNF
#eval dumpCNF "zero" zeroCNF
