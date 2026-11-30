import RealTowerSoundness
import G510Edges

namespace HN.G510

open PlaneColouring

private theorem radicands_nonneg : ∀ r ∈ ([3, 5, 11] : List ℚ), 0 ≤ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

/-- The exact real coordinates of the 510 vertices. -/
noncomputable def realPoint (v : Fin 510) : ℝ × ℝ :=
  (Tower.eval [3, 5, 11] (pt v).1, Tower.eval [3, 5, 11] (pt v).2)

/-- Each listed edge joins points whose real squared Euclidean distance is one. -/
theorem real_edges_unit : ∀ e ∈ edges,
    ((realPoint e.1).1 - (realPoint e.2).1)^2 +
      ((realPoint e.1).2 - (realPoint e.2).2)^2 = 1 := by
  intro e he
  exact real_sq_dist_of_towerUnitTest [3, 5, 11] radicands_nonneg
    (pt e.1) (pt e.2) (edges_unit e he)

#print axioms real_edges_unit

end HN.G510
