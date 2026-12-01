import G510FiniteLower
import G510FiveColourPacked

namespace HN.G510

/-- Five colours suffice for G510, and four do not. -/
theorem chromatic_five_witness :
    (∃ colour : Fin 510 → Fin 5, ∀ e ∈ edges, colour e.1 ≠ colour e.2) ∧
    (¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2) :=
  ⟨⟨fiveColour, fiveColour_is_proper⟩, no_four_colouring_via_raw⟩

#print axioms chromatic_five_witness

end HN.G510
