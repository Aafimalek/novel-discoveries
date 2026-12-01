import WeightedAnchorRanks

/-!
# Static gate bounds for branch heads

All positions are one-based positions inside the exclusive branch
`Branch a b`, read from an arbitrary `Ranking P n`.

* `branchPosition_le_gate`: a branch label is preceded only by branch labels
  that are not its strict successors.
* `branchPosition_le_earlierGate`: if `x` precedes `y`, then `x` is preceded
  only by labels that are neither strict successors of `x` nor above `y`.
* `anchorSum_ge`: the exact two-anchor rank credit
  `min |D(u)| |D(v)| + |D(u) ∪ D(v)|` is a lower bound for `pos u + pos v`.
* `weightedHeads_of_gates`: the weighted head sum is bounded by one of two
  static gate expressions, according to which head comes first.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

/-- Branch labels that are neither strict successors of `x` nor above or equal
to `y`. When `x` precedes `y`, these are the only possible branch labels at or
before `x`. -/
def earlierGate (a b x y : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun z => Branch a b z ∧ ¬ x < z ∧ ¬ y ≤ z)

omit [DecidableEq P] in
theorem mem_earlierGate {a b x y z : P} :
    z ∈ earlierGate a b x y ↔ Branch a b z ∧ ¬ x < z ∧ ¬ y ≤ z := by
  classical
  simp [earlierGate]

omit [DecidableEq P] in
theorem mem_pooledUpper' {a b x z : P} :
    z ∈ pooledUpper a b x ↔ Branch a b z ∧ ¬ x < z := by
  classical
  simp [pooledUpper]

omit [DecidableEq P] in
theorem mem_pooledLower' {a b x z : P} :
    z ∈ pooledLower a b x ↔ Branch a b z ∧ z ≤ x := by
  classical
  simp [pooledLower]

theorem branchPosition_eq_card_insert (a b x : P) (R : Ranking P n) :
    branchPosition R a b x = (insert x (beforeSet R x (Branch a b))).card := by
  have absent : x ∉ beforeSet R x (Branch a b) :=
    fun h => lt_irrefl _ (mem_beforeSet.mp h).2
  rw [Finset.card_insert_of_notMem absent]
  rfl

/-- Gate bound: the position of a branch label is at most the number of
branch labels that are not its strict successors. -/
theorem branchPosition_le_gate {a b x : P} (R : Ranking P n) (hx : Branch a b x) :
    branchPosition R a b x ≤ (pooledUpper a b x).card := by
  rw [branchPosition_eq_card_insert]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact mem_pooledUpper'.mpr ⟨hx, lt_irrefl _⟩
  · obtain ⟨hzB, hzx⟩ := mem_beforeSet.mp hz
    exact mem_pooledUpper'.mpr ⟨hzB, fun hlt => lt_asymm hzx (R.mono hlt)⟩

/-- Earlier-head gate bound. -/
theorem branchPosition_le_earlierGate {a b x y : P} (R : Ranking P n)
    (hx : Branch a b x) (h : R.rank x < R.rank y) :
    branchPosition R a b x ≤ (earlierGate a b x y).card := by
  rw [branchPosition_eq_card_insert]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact mem_earlierGate.mpr ⟨hx, lt_irrefl _,
      fun hyz => not_lt_of_ge (R.mono.monotone hyz) h⟩
  · obtain ⟨hzB, hzx⟩ := mem_beforeSet.mp hz
    exact mem_earlierGate.mpr ⟨hzB, fun hlt => lt_asymm hzx (R.mono hlt),
      fun hyz => not_lt_of_ge (R.mono.monotone hyz) (hzx.trans h)⟩

theorem card_lower_le_union_left (a b u v : P) :
    (pooledLower a b u).card ≤ (pooledLower a b u ∪ pooledLower a b v).card :=
  Finset.card_le_card Finset.subset_union_left

theorem card_lower_le_union_right (a b u v : P) :
    (pooledLower a b v).card ≤ (pooledLower a b u ∪ pooledLower a b v).card :=
  Finset.card_le_card Finset.subset_union_right

/-- Exact two-anchor credit, valid for every pair of labels (equal,
comparable, or incomparable). -/
theorem anchorSum_ge (a b u v : P) (R : Ranking P n) :
    min (pooledLower a b u).card (pooledLower a b v).card +
        (pooledLower a b u ∪ pooledLower a b v).card ≤
      branchPosition R a b u + branchPosition R a b v := by
  have hu := card_lower_le_union_left a b u v
  have hv := card_lower_le_union_right a b u v
  rcases weightedAnchorRanks_of_downsets (n := n) (a := a) (b := b) (u := u) (v := v)
      (size := (pooledLower a b u ∪ pooledLower a b v).card)
      (alpha := (pooledLower a b u ∪ pooledLower a b v).card - (pooledLower a b u).card)
      (beta := (pooledLower a b u ∪ pooledLower a b v).card - (pooledLower a b v).card)
      rfl (by omega) (by omega) R with h | h
  · have := Nat.min_le_left (pooledLower a b u).card (pooledLower a b v).card
    omega
  · have := Nat.min_le_right (pooledLower a b u).card (pooledLower a b v).card
    omega

/-- Weighted head bound from the two static gate expressions. -/
theorem weightedHeads_of_gates {a b x y : P} (R : Ranking P n) (p q : Nat)
    (hxy : x ≠ y) (hx : Branch a b x) (hy : Branch a b y) :
    p * branchPosition R a b x + q * branchPosition R a b y ≤
        p * (earlierGate a b x y).card + q * (pooledUpper a b y).card ∨
      p * branchPosition R a b x + q * branchPosition R a b y ≤
        p * (pooledUpper a b x).card + q * (earlierGate a b y x).card := by
  rcases lt_trichotomy (R.rank x) (R.rank y) with h | h | h
  · exact Or.inl (Nat.add_le_add
      (Nat.mul_le_mul_left p (branchPosition_le_earlierGate R hx h))
      (Nat.mul_le_mul_left q (branchPosition_le_gate R hy)))
  · exact absurd (R.inj h) hxy
  · exact Or.inr (Nat.add_le_add
      (Nat.mul_le_mul_left p (branchPosition_le_gate R hx))
      (Nat.mul_le_mul_left q (branchPosition_le_earlierGate R hy h)))

#print axioms branchPosition_le_gate
#print axioms branchPosition_le_earlierGate
#print axioms anchorSum_ge
#print axioms weightedHeads_of_gates

end
end WidthThree.BlockPropagation
