import G510GraphBridge
import G510RawBridge
import G510KernelTerminal
import G510PlaneBridge

namespace HN.G510

theorem no_four_colouring_via_raw :
    ¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2 :=
  no_four_colouring_of_coreUnsat RawBridge.core_subsumed coreUnsat

theorem unit_distance_plane_requires_five :
    ¬ ∃ colour : ℝ × ℝ → Fin 4, ∀ p q, (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 →
        colour p ≠ colour q :=
  no_four_colour_plane_of_graph no_four_colouring_via_raw

#print axioms RawBridge.core_subsumed
#print axioms coreUnsat
#print axioms no_four_colouring_via_raw
#print axioms unit_distance_plane_requires_five

end HN.G510
