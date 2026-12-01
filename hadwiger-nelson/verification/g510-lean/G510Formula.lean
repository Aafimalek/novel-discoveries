import G510Edges
import ColourCNF
import G510ProofCore

namespace HN.G510
open HN.ColourCNF

deriving instance DecidableEq for Sat.Literal
instance : DecidableEq Sat.Clause := inferInstanceAs (DecidableEq (List Sat.Literal))

def edgesNat : List (Nat × Nat) := edges.map (fun e => (e.1.val, e.2.val))
def fixedCols : List (Nat × Nat) := [(0, 0), (3, 1), (4, 2)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem core_eq : HN.G510.core.cnf = colourFmla 510 4 edgesNat fixedCols := by
  decide +kernel

theorem triangle : ((0 : Fin 510), (3 : Fin 510)) ∈ edges ∧ ((3 : Fin 510), (4 : Fin 510)) ∈ edges ∧
    ((0 : Fin 510), (4 : Fin 510)) ∈ edges := by
  decide +kernel

#print axioms core_eq
#print axioms triangle

end HN.G510
