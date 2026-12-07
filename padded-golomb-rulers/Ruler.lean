import Std

namespace PaddedRuler

/-- Count the set bits in the lowest n binary positions, stopping at zero. -/
def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x == 0 then 0 else x % 2 + countBits n (x / 2)

def valid (holes : List Nat) (diameter b cap : Nat) : Bool :=
  let missing := holes.foldl (fun mask h => mask ||| (1 <<< h)) 0
  let marks := (2^(diameter+1) - 1) ^^^ missing
  holes.all (fun h => 0 < h && h < diameter) &&
    (countBits (diameter+1) marks == cap + b) &&
    (List.range diameter).all fun i =>
      countBits (diameter+1) (marks &&& (marks >>> (i+1))) ≤ cap

def holes32 : List Nat :=
  [7,12,19,23,30,36,43,46,53,60,65,71,75,81,87,92,101,110,119,128,133,141,145,
   153,159,167,170,178,185,193,195]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The two explicit upper-bound witnesses for the first new threshold. -/
theorem witnesses32 : valid holes32 202 32 140 = true ∧
    valid (6 :: holes32) 202 32 139 = true := by decide +kernel

#print axioms witnesses32

end PaddedRuler
