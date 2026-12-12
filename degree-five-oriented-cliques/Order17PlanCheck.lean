import Order17Plans

open Finset

namespace DegreeFiveOClique.Census

def accepts (branches : List SearchBranch) (b : ℤ) (counts : Histogram) : Bool :=
  branches.any fun z => z.flags == b && decide (counts ∈ z.allowed)

def checkCounts (s : Nat) (row : CaseRow) (branches : List SearchBranch) (m t : ℤ) : Bool :=
  let b := rowFlags row + (m + t)
  let n := twiceBudget s b
  let p := (12 - anchorDelta s - (∑ i, nearDelta s row i) + 2*m - 4*t) / 2
  decide (n < 2 * ((∑ i, row.degrees i) - 12)) ||
    decide (weightTarget s row < -6 * n) ||
    decide ((if sharpUpper s row t then 4 else 6) * n < weightTarget s row) ||
    accepts branches b (m,12-m-t-p,p,t)

def checkRow (s : Nat) (row : CaseRow) : RowPlan → Bool
  | .split branches => (List.range 4).all fun m =>
      (List.range 4).all fun t => checkCounts s row branches m t
  | _ => true

def checkPlans (s : Nat) : Bool :=
  (List.range (table s).size).all fun i =>
    match (table s)[i]?, (plans s)[i]? with
    | some row, some plan => checkRow s row plan
    | _, _ => false

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem plans1_ok : checkPlans 1 = true := by decide +kernel
theorem plans2_ok : checkPlans 2 = true := by decide +kernel

end DegreeFiveOClique.Census
