import OneFanout

namespace SingerCircuit

/-- A true singleton at the interface, whose final output must be false,
    prevents the interface alone from accepting any left-only assignment. -/
theorem interface_left_rejected (outside : Bool → Bool)
    (empty : outside false = false) (selection : Bool)
    (selected : selection = true) (singleton : outside selection = false) :
    ∀ value, outside value = false := by
  intro value
  cases value
  · exact empty
  · simpa [selected] using singleton

/-- A nonempty rectangular cut with no inner neighbors contains every left
    vertex in its left factor. If there are two left vertices, the right
    factor is a singleton, provided the cut has no four-cycle. -/
theorem left_vertices_are_twin_leaves {A B : Type}
    (left : A → Prop) (right : B → Prop) (edge : A → B → Prop)
    (rect : ∀ a b, edge a b ↔ left a ∧ right b)
    (neighbor : ∀ a, ∃ b, edge a b)
    (manyLeft : ∃ a a' : A, a ≠ a')
    (noFour : ∀ a a' b b', a ≠ a' → b ≠ b' →
      edge a b → edge a b' → edge a' b → edge a' b' → False) :
    ∃ center : B, ∀ a b, edge a b ↔ b = center := by
  have allLeft : ∀ a, left a := fun a => by
    obtain ⟨b, e⟩ := neighbor a
    exact ((rect a b).mp e).1
  obtain ⟨a, a', diff⟩ := manyLeft
  have oneRight : ∀ b b', right b → right b' → b = b' := by
    rcases rectangle_one_side left right edge rect noFour with h | h
    · exact False.elim (diff (h a a' (allLeft a) (allLeft a')))
    · exact h
  obtain ⟨center, center_edge⟩ := neighbor a
  have center_right := ((rect a center).mp center_edge).2
  refine ⟨center, ?_⟩
  intro x y
  constructor
  · intro e
    exact oneRight y center ((rect x y).mp e).2 center_right
  · intro eq
    subst y
    exact (rect x center).mpr ⟨allLeft x, center_right⟩

/-- A connected tree cone with v vertices and d wires to the exterior
    uses v-1 internal edges. Its removal lowers surplus by d-1. -/
theorem cone_removal_surplus (V E v d V' E' : Nat)
    (nonempty : 0 < v) (vertices : V = v + V')
    (edges : E = (v - 1) + d + E') (branches : 1 ≤ d)
    (outside : V' ≤ E' + 1) :
    E + 1 - V = (d - 1) + (E' + 1 - V') := by
  omega

inductive Moves {S : Type} (step : S → S → Prop) : Nat → S → S → Prop where
  | done (s : S) : Moves step 0 s s
  | more {n s t u} : step s t → Moves step n t u → Moves step (n + 1) s u

/-- The abstract induction that transports fanout charging to a finite
    search. The hypotheses supply the graph-to-circuit simulation. -/
theorem some_star_within_budget {S : Type} (star : S → Prop) (step : S → S → Prop)
    (models : Nat → S → Prop)
    (zero : ∀ s, models 0 s → star s)
    (peel : ∀ n s, models (n + 1) s → ¬ star s →
      ∃ t, step s t ∧ models n t)
    (q : Nat) (s : S) (realized : models q s) :
    ∃ k ≤ q, ∃ t, Moves step k s t ∧ star t := by
  induction q generalizing s with
  | zero =>
    exact ⟨0, Nat.le_refl _, s, Moves.done _, zero s realized⟩
  | succ n ih =>
    classical
    by_cases hs : star s
    · exact ⟨0, Nat.zero_le _, s, Moves.done _, hs⟩
    · obtain ⟨u, su, mod⟩ := peel n s realized hs
      obtain ⟨k, hk, t, ut, ht⟩ := ih u mod
      exact ⟨k + 1, Nat.succ_le_succ hk, t, Moves.more su ut, ht⟩

#print axioms interface_left_rejected
#print axioms left_vertices_are_twin_leaves
#print axioms cone_removal_surplus
#print axioms some_star_within_budget

end SingerCircuit
