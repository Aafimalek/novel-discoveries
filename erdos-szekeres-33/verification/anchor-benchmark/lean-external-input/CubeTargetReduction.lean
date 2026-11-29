import CubePartition
import TargetReduction

namespace ES33.ExternalInput

open ES33.EndpointConcrete
open Std.Tactic.BVDecide.LRAT

/-- Four checked LRATs over the byte-parsed derived documents suffice for
the geometric target. The parent parser and checker compare complete rows. -/
theorem es33_of_parsed_target32_four_lrats {bytes : List UInt8} {parent : Document}
    (parentAccepted : parseTarget32 bytes = some parent)
    {cubeBytes : Bool → Bool → List UInt8}
    {actions : Bool → Bool → Array IntAction}
    (verified : ∀ a b, checkParsedCubeProof parent (cubeBytes a b) a b (actions a b) = .ok true)
    (p : Fin 33 ↪ Plane) (gp : GeneralPositionAll p) :
    ∃ s : Finset Plane, s ⊆ Finset.univ.map p ∧ s.card = 7 ∧ ConvexPosition s :=
  es33_of_parsed_target32_unsat parentAccepted
    (parent_unsat_of_cubes fun a b => parsed_cube_unsat_of_checked (verified a b)) p gp

#print axioms es33_of_parsed_target32_four_lrats

end ES33.ExternalInput
