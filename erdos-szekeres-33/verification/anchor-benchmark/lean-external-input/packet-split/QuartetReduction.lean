import TargetReduction

namespace ES33.ExternalInput

open ES33.EndpointConcrete ES33.Numbering
open Std.Tactic.BVDecide.LRAT

/-- The signotope packet for zero-based points (0, 10, 21, 31). -/
def quartetPacket : NumberedCNF :=
  [[-245, -3585, 255], [-255, -3585, 420], [-245, -420, 255],
   [245, 3585, -255], [255, 3585, -420], [245, 420, -255]]

/-- These are exactly the four signs left by all six packet clauses. -/
def quartetAllowed : Bool → Bool → Bool → Bool → Bool
  | false, false, false, _ => true
  | false, false, true, true => true
  | false, true, true, true => true
  | true, false, false, false => true
  | true, true, false, false => true
  | true, true, true, _ => true
  | _, _, _, _ => false

def quartetRows (rows : NumberedCNF) (a b c d : Bool) : NumberedCNF :=
  rows ++ [[if a then 245 else -245], [if b then 255 else -255],
           [if c then 420 else -420], [if d then 3585 else -3585]]

theorem quartetAllowed_of_satisfies {v : Nat → Bool}
    (hs : NumberedSatisfies v quartetPacket) :
    quartetAllowed (v 245) (v 255) (v 420) (v 3585) = true := by
  have h1 := hs [-245, -3585, 255] (by simp [quartetPacket])
  have h2 := hs [-255, -3585, 420] (by simp [quartetPacket])
  have h3 := hs [-245, -420, 255] (by simp [quartetPacket])
  have h4 := hs [245, 3585, -255] (by simp [quartetPacket])
  have h5 := hs [255, 3585, -420] (by simp [quartetPacket])
  have h6 := hs [245, 420, -255] (by simp [quartetPacket])
  cases ha : v 245 <;> cases hb : v 255 <;> cases hc : v 420 <;> cases hd : v 3585 <;>
    simp_all [quartetAllowed, numberedHolds]

private theorem sat_matching_quartet {rows : NumberedCNF} {v : Nat → Bool}
    (sat : NumberedSatisfies v rows) :
    NumberedSatisfies v (quartetRows rows (v 245) (v 255) (v 420) (v 3585)) := by
  intro row mem
  rcases List.mem_append.mp mem with original | unit
  · exact sat row original
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at unit
    rcases unit with rfl | rfl | rfl | rfl
    · cases h : v 245 <;> simp [h, numberedHolds]
    · cases h : v 255 <;> simp [h, numberedHolds]
    · cases h : v 420 <;> simp [h, numberedHolds]
    · cases h : v 3585 <;> simp [h, numberedHolds]

/-- The four signs of any parent model pick one of the eight allowed cubes. -/
theorem parent_unsat_of_quartet {rows : NumberedCNF}
    (packetPresent : ∀ row ∈ quartetPacket, row ∈ rows)
    (unsat : ∀ a b c d, quartetAllowed a b c d = true →
      ¬ ∃ v, NumberedSatisfies v (quartetRows rows a b c d)) :
    ¬ ∃ v, NumberedSatisfies v rows := by
  rintro ⟨v, sat⟩
  have shows : NumberedSatisfies v quartetPacket := fun row hr => sat row (packetPresent row hr)
  exact unsat (v 245) (v 255) (v 420) (v 3585) (quartetAllowed_of_satisfies shows)
    ⟨v, sat_matching_quartet sat⟩

/-- The dimensions and full ordered body must match the original file and its units. -/
def isQuartetCube (parent derived : Document) (a b c d : Bool) : Bool :=
  derived.vars == parent.vars && derived.rowCount == parent.rowCount + 4 &&
    derived.rows == quartetRows parent.rows a b c d

theorem isQuartetCube_sound {parent derived : Document} {a b c d : Bool}
    (ok : isQuartetCube parent derived a b c d = true) :
    derived.rows = quartetRows parent.rows a b c d := by
  simp only [isQuartetCube, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.2

def checkQuartetProof (parent derived : Document) (a b c d : Bool)
    (actions : Array IntAction) : Except String Bool :=
  if isQuartetCube parent derived a b c d then checkDocumentProof derived actions
  else .error "derived cube does not match parent rows and the four signed units"

theorem quartet_unsat_of_checked {parent derived : Document} {a b c d : Bool}
    {actions : Array IntAction}
    (verified : checkQuartetProof parent derived a b c d actions = .ok true) :
    ¬ ∃ v, NumberedSatisfies v (quartetRows parent.rows a b c d) := by
  unfold checkQuartetProof at verified
  split at verified
  · rename_i h
    rw [← isQuartetCube_sound h]
    exact checkDocumentProof_sound verified
  · contradiction

def checkParsedQuartetProof (parent : Document) (bytes : List UInt8) (a b c d : Bool)
    (actions : Array IntAction) : Except String Bool :=
  match parse bytes with
  | none => .error "derived cube is not canonical DIMACS"
  | some derived => checkQuartetProof parent derived a b c d actions

theorem parsed_quartet_unsat_of_checked {parent : Document} {bytes : List UInt8}
    {a b c d : Bool} {actions : Array IntAction}
    (verified : checkParsedQuartetProof parent bytes a b c d actions = .ok true) :
    ¬ ∃ v, NumberedSatisfies v (quartetRows parent.rows a b c d) := by
  unfold checkParsedQuartetProof at verified
  split at verified
  · contradiction
  · exact quartet_unsat_of_checked verified

/-- Check the packet at the six externally replayed one-based row IDs. -/
def checkQuartetPacket (parent : Document) : Bool :=
  quartetPacket.isPrefixOf (parent.rows.drop 277098)

theorem checkQuartetPacket_sound {parent : Document}
    (ok : checkQuartetPacket parent = true) :
    ∀ row ∈ quartetPacket, row ∈ parent.rows := by
  intro row hm
  have hasPrefix : quartetPacket <+: parent.rows.drop 277098 := List.isPrefixOf_iff_prefix.mp ok
  exact List.mem_of_mem_drop (hasPrefix.subset hm)

/-- There is a convex seven-subset if the exact target's allowed quartet cubes
all have accepted certificates and the supplied target contains the packet. -/
theorem es33_of_parsed_target32_quartet_lrats {bytes : List UInt8} {parent : Document}
    (parentAccepted : parseTarget32 bytes = some parent)
    (packetAccepted : checkQuartetPacket parent = true)
    {cubeBytes : Bool → Bool → Bool → Bool → List UInt8}
    {actions : Bool → Bool → Bool → Bool → Array IntAction}
    (verified : ∀ a b c d, quartetAllowed a b c d = true →
      checkParsedQuartetProof parent (cubeBytes a b c d) a b c d (actions a b c d) = .ok true)
    (p : Fin 33 ↪ Plane) (gp : GeneralPositionAll p) :
    ∃ s : Finset Plane, s ⊆ Finset.univ.map p ∧ s.card = 7 ∧ ConvexPosition s :=
  es33_of_parsed_target32_unsat parentAccepted
    (parent_unsat_of_quartet (checkQuartetPacket_sound packetAccepted) (fun a b c d ok =>
      parsed_quartet_unsat_of_checked (verified a b c d ok))) p gp

#print axioms quartetAllowed_of_satisfies
#print axioms parent_unsat_of_quartet
#print axioms checkQuartetPacket_sound
#print axioms parsed_quartet_unsat_of_checked
#print axioms es33_of_parsed_target32_quartet_lrats

end ES33.ExternalInput
