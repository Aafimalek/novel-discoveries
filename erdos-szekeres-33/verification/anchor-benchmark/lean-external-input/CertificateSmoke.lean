import Certificate

open ES33.ExternalInput
open Std.Tactic.BVDecide.LRAT

-- Executable fixture for variable offset, polarity and original row IDs.
#eval do
  let input := "p cnf 1 2\n1 0\n-1 0\n".toUTF8.data.toList
  let wrong := "p cnf 1 2\n1 0\n1 0\n".toUTF8.data.toList
  let lrat := "3 0 1 2 0\n".toUTF8
  let some d := parse input | throw (IO.userError "valid control rejected by DIMACS parser")
  let some w := parse wrong | throw (IO.userError "altered control rejected by DIMACS parser")
  let .ok proof := parseLRATProof lrat | throw (IO.userError "valid LRAT control did not parse")
  unless check proof (toCheckerCNF d.rows) do
    throw (IO.userError "contradictory-unit proof rejected")
  if check proof (toCheckerCNF w.rows) then
    throw (IO.userError "proof accepted for a satisfiable control")
  IO.println "SMOKE PASSED: parsed unit certificate accepted, wrong polarity rejected"
