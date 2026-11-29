import CubePartition

open ES33.ExternalInput
open Std.Tactic.BVDecide.LRAT

#eval do
  let some parent := parse "p cnf 2 1\n-1 0\n".toUTF8.data.toList |
    throw (IO.userError "could not parse cube smoke parent")
  let good := "p cnf 2 3\n-1 0\n1 0\n2 0\n".toUTF8.data.toList
  let satisfiable := "p cnf 2 3\n-1 0\n-1 0\n2 0\n".toUTF8.data.toList
  let .ok proof := parseLRATProof "4 0 1 2 0\n".toUTF8 |
    throw (IO.userError "could not parse cube smoke LRAT")
  let .ok true := checkParsedCubeProof parent good true true proof |
    throw (IO.userError "valid cube proof rejected")
  let .error _ := checkParsedCubeProof parent good false true proof |
    throw (IO.userError "cube accepted under the wrong polarity")
  let .ok false := checkParsedCubeProof parent satisfiable false true proof |
    throw (IO.userError "expected the satisfiable cube's invalid refutation to fail")
  IO.println "CUBE SMOKE PASSED: checked refutation, wrong polarity and invalid proof"
