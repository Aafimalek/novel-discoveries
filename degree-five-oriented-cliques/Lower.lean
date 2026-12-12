import Main

namespace DegreeFiveOClique

/-- Dybizbański–Ochem–Pinlou–Szepietowski (2020), Lemma 24.
The vertices 0–5 are v, 6–11 are u, 12–15 are x₁–x₄. -/
def arcs16 : List (Fin 16 × Fin 16) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),
   (6,11),(7,6),(8,7),(9,8),(10,9),(11,10),
   (0,6),(1,7),(2,8),(3,9),(4,10),(5,11),
   (9,0),(10,1),(11,2),(6,3),(7,4),(8,5),
   (12,15),(15,14),(14,13),(13,12),
   (13,0),(13,2),(13,4),(15,1),(15,3),(15,5),
   (6,12),(8,12),(10,12),(7,14),(9,14),(11,14)]

def A16 (i j : Fin 16) : Bool := decide ((i,j) ∈ arcs16)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem known_lower16 : Oclique A16 ∧ (∀ x, inD A16 x + outD A16 x ≤ 5) := by
  unfold Oclique
  decide

#print axioms known_lower16

end DegreeFiveOClique
