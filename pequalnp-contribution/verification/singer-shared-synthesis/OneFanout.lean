import Init

namespace SingerCircuit

/-- Fix all other variables at zero. With one bit from the left block,
the true cross pairs form a rectangle whenever right singletons are false. -/
theorem interface_rectangle {A B : Type} (left : A → Bool) (output : Bool → B → Bool)
    (noSingleton : ∀ b, output false b = false) (a : A) (b : B) :
    output (left a) b = true ↔ left a = true ∧ output true b = true := by
  cases h : left a <;> simp [noSingleton]

/-- A rectangle in a bipartite graph without a four-cycle has at most one
vertex on one of its two sides. -/
theorem rectangle_one_side {A B : Type} (left : A → Prop) (right : B → Prop)
    (edge : A → B → Prop)
    (rect : ∀ a b, edge a b ↔ left a ∧ right b)
    (noFour : ∀ a a' b b', a ≠ a' → b ≠ b' →
      edge a b → edge a b' → edge a' b → edge a' b' → False) :
    (∀ a a', left a → left a' → a = a') ∨
      (∀ b b', right b → right b' → b = b') := by
  classical
  by_cases h : ∃ a a', left a ∧ left a' ∧ a ≠ a'
  · obtain ⟨a, a', ha, ha', hne⟩ := h
    right
    intro b b' hb hb'
    by_cases he : b = b'
    · exact he
    · exact False.elim (noFour a a' b b' hne he
        ((rect a b).mpr ⟨ha, hb⟩) ((rect a b').mpr ⟨ha, hb'⟩)
        ((rect a' b).mpr ⟨ha', hb⟩) ((rect a' b').mpr ⟨ha', hb'⟩))
  · left
    intro a a' ha ha'
    by_cases he : a = a'
    · exact he
    · exact False.elim (h ⟨a, a', ha, ha', he⟩)

private theorem outgoing_at_least_length (ds : List Nat)
    (hpos : ∀ d ∈ ds, 0 < d) : ds.length ≤ ds.sum := by
  induction ds with
  | nil => decide
  | cons head rest ih =>
    have hh := hpos head (by simp)
    have ht := ih (fun d hd => hpos d (by simp [hd]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem all_one_of_sum_eq_length (ds : List Nat) (positive : ∀ d ∈ ds, 0 < d)
    (length_eq : ds.sum = ds.length) (d : Nat) (member : d ∈ ds) : d = 1 := by
  induction ds with
  | nil => simp at member
  | cons head rest ih =>
    have head_pos := positive head (by simp)
    have tail_pos k (hk : k ∈ rest) := positive k (by simp [hk])
    have lower := outgoing_at_least_length rest tail_pos
    simp only [List.sum_cons, List.length_cons] at length_eq
    rcases List.mem_cons.mp member with he | ht
    · omega
    · exact ih tail_pos (by omega) ht

/-- An edge-count excess of one over the minimum positive outdegree sum
leaves exactly one outdegree-two node. -/
theorem one_excess (ds : List Nat) (hpos : ∀ d ∈ ds, 0 < d)
    (hsum : ds.sum = ds.length + 1) :
    ds.count 2 = 1 ∧ ∀ d ∈ ds, d = 1 ∨ d = 2 := by
  induction ds with
  | nil => simp at hsum
  | cons head rest ih =>
    have hh := hpos head (by simp)
    have ht d (hd : d ∈ rest) := hpos d (by simp [hd])
    have hlo := outgoing_at_least_length rest ht
    simp only [List.sum_cons, List.length_cons] at hsum
    have hhead : head = 1 ∨ head = 2 := by omega
    rcases hhead with h | h
    · subst head
      obtain ⟨count, members⟩ := ih ht (by omega)
      exact ⟨by simpa using count, fun d hd =>
        (List.mem_cons.mp hd).elim Or.inl (members d)⟩
    · subst head
      have allOne := all_one_of_sum_eq_length rest ht (by omega)
      have noTwo : 2 ∉ rest := fun hm => by have h := allOne 2 hm; omega
      have hc : rest.count 2 = 0 := List.count_eq_zero_of_not_mem noTwo
      exact ⟨by simp [hc], fun d hd =>
        (List.mem_cons.mp hd).elim Or.inr (fun hm => Or.inl (allOne d hm))⟩

#print axioms interface_rectangle
#print axioms rectangle_one_side
#print axioms one_excess

end SingerCircuit
