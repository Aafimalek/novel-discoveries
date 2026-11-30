import Mathlib.Tactic.Sat.FromLRAT

/-!
# Graph-colouring CNF semantics (generic)

`colourFmla n k E F` is the DIMACS colouring formula used by the solver:
for each vertex `u < n` the clause `x(u,0) ∨ … ∨ x(u,k-1)`, then for each edge
`(i,j)` in `E` and colour `t` the clause `¬x(i,t) ∨ ¬x(j,t)`, then a unit clause
`x(v,c)` for each pair `(v,c)` in `F`; the variable `x(u,t)` is Mathlib's
`Sat.Literal` index `u*k+t` (DIMACS variable `u*k+t+1`).
A colouring that is proper on `E` and agrees with `F` satisfies the formula.
-/

namespace HN.ColourCNF

open Sat

def vertexClause (k u : Nat) : Clause := (List.range k).map (fun t => Literal.pos (u * k + t))

def edgeClauses (k : Nat) (e : Nat × Nat) : List Clause :=
  (List.range k).map (fun t => [Literal.neg (e.1 * k + t), Literal.neg (e.2 * k + t)])

def unitClause (k : Nat) (f : Nat × Nat) : Clause := [Literal.pos (f.1 * k + f.2)]

def colourFmla (n k : Nat) (E F : List (Nat × Nat)) : Fmla :=
  (List.range n).map (vertexClause k) ++ E.flatMap (edgeClauses k) ++ F.map (unitClause k)

/-- The valuation of a colouring: `x(u,t)` holds iff `col u = t`. -/
def val (k : Nat) (col : Nat → Nat) : Valuation := fun i => col (i / k) = i % k

theorem satisfies_of_mem (v : Valuation) :
    ∀ (c : List Literal) (l : Literal), l ∈ c → ¬ v.neg l → v.satisfies c
  | [], _, h, _ => by simp at h
  | a :: c, l, h, hl => by
    show v.neg a → v.satisfies c
    intro ha
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd ha hl
    · exact satisfies_of_mem v c l h hl

theorem val_iff {k : Nat} (col : Nat → Nat) (u t : Nat) (ht : t < k) :
    val k col (u * k + t) ↔ col u = t := by
  have hk : 0 < k := by omega
  have h1 : (u * k + t) / k = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : (u * k + t) % k = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [val, h1, h2]

theorem colourFmla_sat (n k : Nat) (E F : List (Nat × Nat)) (col : Nat → Nat)
    (hcol : ∀ u, col u < k)
    (hE : ∀ e ∈ E, col e.1 ≠ col e.2)
    (hF : ∀ f ∈ F, col f.1 = f.2) :
    (val k col).satisfies_fmla (colourFmla n k E F) := by
  constructor
  intro c hc
  simp only [colourFmla, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with (⟨u, -, rfl⟩ | ⟨e, he, hc⟩) | ⟨f, hf, rfl⟩
  · -- vertex clause, witnessed by colour `col u`
    refine satisfies_of_mem _ _ (Literal.pos (u * k + col u)) ?_ ?_
    · exact List.mem_map.mpr ⟨col u, List.mem_range.mpr (hcol u), rfl⟩
    · intro h; exact h ((val_iff col u (col u) (hcol u)).mpr rfl)
  · simp only [edgeClauses] at hc
    obtain ⟨t, htRange, hClause⟩ := List.mem_map.mp hc
    have ht := List.mem_range.mp htRange
    subst c
    by_cases h1 : col e.1 = t
    · refine satisfies_of_mem _ _ (Literal.neg (e.2 * k + t)) (by simp) ?_
      intro h
      exact hE e he (h1.trans ((val_iff col e.2 t ht).mp h).symm)
    · refine satisfies_of_mem _ _ (Literal.neg (e.1 * k + t)) (by simp) ?_
      intro h
      exact h1 ((val_iff col e.1 t ht).mp h)
  · have h := hF f hf
    refine satisfies_of_mem _ _ (Literal.pos (f.1 * k + f.2)) (by simp [unitClause]) ?_
    intro hn
    exact hn ((val_iff col f.1 f.2 (h ▸ hcol f.1)).mpr h)

/-- Refuting the formula rules out every such colouring. -/
theorem no_colouring_of_refutation (n k : Nat) (E F : List (Nat × Nat))
    (refute : Fmla.proof (colourFmla n k E F) Clause.nil) (col : Nat → Nat)
    (hcol : ∀ u, col u < k) (hE : ∀ e ∈ E, col e.1 ≠ col e.2)
    (hF : ∀ f ∈ F, col f.1 = f.2) : False :=
  refute _ (colourFmla_sat n k E F col hcol hE hF)

#print axioms colourFmla_sat
#print axioms no_colouring_of_refutation

end HN.ColourCNF
