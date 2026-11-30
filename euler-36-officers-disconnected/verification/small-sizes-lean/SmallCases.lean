import SmallMatchLink

/-!
# Case splits for the size-14/15/16 formulas

`Valid N m c` says that the clause `c` holds under the canonical valuation of every
normalized design (`Hyp D N m`).  A refutation of a formula whose clauses are valid or
unit clauses of a cube proves the negation of the cube valid (`valid_of_cube`); valid
clauses can then serve as lemma clauses of further formulas (`valid_of_lemmas`); a valid
empty clause excludes every design (`no_design_of_valid`).
-/

namespace LatinGap.Small

/-- The clause `c` holds for every normalized design of size `N` and minimum frequency `m`. -/
def Valid (N m : ℕ) (c : List Sat.Literal) : Prop :=
  ∀ D : Design 6, Hyp D N m → (val D).satisfies c

theorem valid_okClause {N m : ℕ} (c : List Sat.Literal) (h : okClause N m c = true) :
    Valid N m c :=
  fun _ H => okClause_sound H h

theorem valid_okClauseM {N : ℕ} (c : List Sat.Literal) (h : okClauseM N c = true) :
    Valid N 1 c :=
  fun _ H => okClauseM_sound H h

/-- `c` is the unit clause of a literal of `cube`. -/
def unitOf (cube : List Sat.Literal) : List Sat.Literal → Bool
  | [l] => cube.any (litEqb l)
  | _ => false

theorem litTrue_negate {v : Sat.Valuation} {l : Sat.Literal} (h : ¬ LitTrue v l) :
    LitTrue v l.negate := by
  cases l <;> simp_all [LitTrue, Sat.Literal.negate]

/-- A refutation of valid clauses plus the units of a cube proves the negated cube. -/
theorem valid_of_cube {N m : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → Valid N m c) (cube : List Sat.Literal) (f : Sat.Fmla)
    (hf : f.proof []) (hall : f.all (fun c => ok c || unitOf cube c) = true) :
    Valid N m (cube.map Sat.Literal.negate) := by
  intro D H
  by_contra hneg
  have hcube : ∀ l ∈ cube, LitTrue (val D) l := by
    intro l hl
    by_contra hl'
    exact hneg (satisfies_of_mem (List.mem_map_of_mem hl) (litTrue_negate hl'))
  refine hf (val D) ⟨fun c hc => ?_⟩
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h D H
  · rcases c with _ | ⟨l, _ | ⟨l2, t⟩⟩
    · exact absurd h (by simp [unitOf])
    · obtain ⟨l', hl', he⟩ := List.any_eq_true.mp (show cube.any (litEqb l) = true from h)
      rw [litEqb_eq he]
      exact satisfies_of_mem (List.mem_singleton_self _) (hcube l' hl')
    · exact absurd h (by simp [unitOf])

/-- Every clause of the list is valid (stated by recursion so that a proof is a tuple). -/
def AllValid (N m : ℕ) : List (List Sat.Literal) → Prop
  | [] => True
  | c :: L => Valid N m c ∧ AllValid N m L

theorem AllValid.mem {N m : ℕ} {L : List (List Sat.Literal)} (h : AllValid N m L) :
    ∀ c ∈ L, Valid N m c := by
  induction L with
  | nil => simp
  | cons c' L ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

/-- A checker extended by finitely many valid lemma clauses. -/
theorem valid_of_lemmas {N m : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → Valid N m c) (L : List (List Sat.Literal))
    (hL : ∀ c ∈ L, Valid N m c) :
    ∀ c, (ok c || L.any (clEqb c)) = true → Valid N m c := by
  intro c h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h
  · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
    rw [clEqb_eq he]
    exact hL c' hc'

/-- A refutation of valid clauses proves the empty clause valid. -/
theorem valid_empty {N m : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → Valid N m c) (f : Sat.Fmla) (hf : f.proof [])
    (hall : f.all ok = true) : Valid N m [] :=
  fun D H => hf (val D) ⟨fun c hc => hok c (List.all_eq_true.mp hall c hc) D H⟩

/-- A valid empty clause excludes every design of size `N` with minimum frequency `m`. -/
theorem no_design_of_valid {N m : ℕ} (h : Valid N m []) {D : Design 6} (hL : Linear D)
    (hS : Saturated D) (hC : D.card = N) (hmin : ∀ x, m ≤ freq D x) {x : Label 6}
    (hx : freq D x = m) : False := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal hL hS hmin hx
  exact h D' ⟨h1, h2, h3.trans hC, h4⟩

end LatinGap.Small

#print axioms LatinGap.Small.valid_of_cube
#print axioms LatinGap.Small.valid_of_lemmas
#print axioms LatinGap.Small.no_design_of_valid
