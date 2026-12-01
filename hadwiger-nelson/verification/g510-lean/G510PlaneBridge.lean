import G510RealEdges

namespace HN.G510

/-- A proper colouring of the real plane pulls back to every listed G510 unit edge. -/
theorem no_four_colour_plane_of_graph
    (hGraph : ¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2) :
    ¬ ∃ colour : ℝ × ℝ → Fin 4, ∀ p q, (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 →
        colour p ≠ colour q := by
  rintro ⟨colour, proper⟩
  apply hGraph
  refine ⟨fun i => colour (realPoint i), ?_⟩
  intro e he
  exact proper (realPoint e.1) (realPoint e.2) (real_edges_unit e he)

#print axioms no_four_colour_plane_of_graph

end HN.G510
