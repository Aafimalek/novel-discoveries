import RealChainExclusions
import Certificate

namespace ES33.ExternalInput

open ES33.EndpointConcrete ES33.Numbering

/-- The certificate checker can consume the numbered rows returned by the
raw-byte frontend. Acceptance and UNSAT of those exact rows suffice for ES33. -/
theorem es33_of_parsed_target32_unsat {bytes : List UInt8} {d : Document}
    (accepts : parseTarget32 bytes = some d)
    (unsat : ¬ ∃ a, NumberedSatisfies a d.rows)
    (p : Fin 33 ↪ Plane) (gp : GeneralPositionAll p) :
    ∃ s : Finset Plane, s ⊆ Finset.univ.map p ∧ s.card = 7 ∧ ConvexPosition s := by
  have exactRows := (parseTarget32_sound accepts).2.2.2
  apply es33_of_internal_target32_unsat _ p gp
  rw [← exactRows]
  exact unsat

#print axioms es33_of_parsed_target32_unsat

/-- Only exact target-file acceptance and the result of the checked LRAT
predicate on those same rows are needed for the geometric conclusion. -/
theorem es33_of_parsed_target32_lrat {bytes : List UInt8} {d : Document}
    (accepts : parseTarget32 bytes = some d)
    {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (verified : checkDocumentProof d proof = .ok true)
    (p : Fin 33 ↪ Plane) (gp : GeneralPositionAll p) :
    ∃ s : Finset Plane, s ⊆ Finset.univ.map p ∧ s.card = 7 ∧ ConvexPosition s :=
  es33_of_parsed_target32_unsat accepts (checkDocumentProof_sound verified) p gp

#print axioms es33_of_parsed_target32_lrat

end ES33.ExternalInput
