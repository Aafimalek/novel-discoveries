import G510GraphBridge
import G510RawBridge
import G510KernelTerminal

namespace HN.G510

theorem no_four_colouring_via_raw :
    ¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2 :=
  no_four_colouring_of_coreUnsat RawBridge.core_subsumed coreUnsat

#print axioms no_four_colouring_via_raw

end HN.G510
