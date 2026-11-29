import Certificate

namespace ES33.ExternalInput

open ES33.Numbering
open Std.Tactic.BVDecide.LRAT

/-- The two units appended by the exact file split, in DIMACS variables 1 and 2. -/
def cubeRows (rows : NumberedCNF) (a b : Bool) : NumberedCNF :=
  rows ++ [[if a then 1 else -1], [if b then 2 else -2]]

private theorem sat_matching_cube {rows : NumberedCNF} {v : Nat → Bool}
    (sat : NumberedSatisfies v rows) :
    NumberedSatisfies v (cubeRows rows (v 1) (v 2)) := by
  intro row mem
  rcases List.mem_append.mp mem with original | unit
  · exact sat row original
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at unit
    rcases unit with rfl | rfl
    · cases h : v 1 <;> simp [h, numberedHolds]
    · cases h : v 2 <;> simp [h, numberedHolds]

/-- Checking all four Boolean cubes excludes a satisfying assignment to the parent. -/
theorem parent_unsat_of_cubes {rows : NumberedCNF}
    (unsat : ∀ a b, ¬ ∃ v, NumberedSatisfies v (cubeRows rows a b)) :
    ¬ ∃ v, NumberedSatisfies v rows := by
  rintro ⟨v, sat⟩
  exact unsat (v 1) (v 2) ⟨v, sat_matching_cube sat⟩

/-- Check the dimensions and full ordered body of a purported derived file. -/
def isCube (parent derived : Document) (a b : Bool) : Bool :=
  derived.vars == parent.vars && derived.rowCount == parent.rowCount + 2 &&
    derived.rows == cubeRows parent.rows a b

theorem isCube_sound {parent derived : Document} {a b : Bool}
    (ok : isCube parent derived a b = true) : derived.rows = cubeRows parent.rows a b := by
  simp only [isCube, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.2

def checkCubeProof (parent derived : Document) (a b : Bool)
    (actions : Array IntAction) : Except String Bool :=
  if isCube parent derived a b then checkDocumentProof derived actions
  else .error "derived cube does not match parent rows and the two signed units"

theorem cube_unsat_of_checked {parent derived : Document} {a b : Bool}
    {actions : Array IntAction} (verified : checkCubeProof parent derived a b actions = .ok true) :
    ¬ ∃ v, NumberedSatisfies v (cubeRows parent.rows a b) := by
  unfold checkCubeProof at verified
  split at verified
  · rename_i h
    rw [← isCube_sound h]
    exact checkDocumentProof_sound verified
  · contradiction

def checkParsedCubeProof (parent : Document) (bytes : List UInt8) (a b : Bool)
    (actions : Array IntAction) : Except String Bool :=
  match parse bytes with
  | none => .error "derived cube is not canonical DIMACS"
  | some derived => checkCubeProof parent derived a b actions

theorem parsed_cube_unsat_of_checked {parent : Document} {bytes : List UInt8} {a b : Bool}
    {actions : Array IntAction}
    (verified : checkParsedCubeProof parent bytes a b actions = .ok true) :
    ¬ ∃ v, NumberedSatisfies v (cubeRows parent.rows a b) := by
  unfold checkParsedCubeProof at verified
  split at verified
  · contradiction
  · exact cube_unsat_of_checked verified

#print axioms parent_unsat_of_cubes
#print axioms isCube_sound
#print axioms cube_unsat_of_checked
#print axioms parsed_cube_unsat_of_checked

end ES33.ExternalInput
