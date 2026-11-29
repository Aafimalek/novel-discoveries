import WeightedBranchGap

namespace WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

private theorem lower_subset_rank_prefix {a b u v : P} (R : Ranking P n)
    (h : R.rank u ≤ R.rank v) :
    pooledLower a b u ⊆ insert v (beforeSet R v (Branch a b)) := by
  intro z hz
  have hLower : Branch a b z ∧ z ≤ u := by simpa [pooledLower] using hz
  have hr : R.rank z ≤ R.rank v := (R.mono.monotone hLower.2).trans h
  by_cases equal : z = v
  · exact Finset.mem_insert.mpr (Or.inl equal)
  · exact Finset.mem_insert.mpr (Or.inr (mem_beforeSet.mpr
      ⟨hLower.1, lt_of_le_of_ne hr (fun eq => equal (R.inj eq))⟩))

private theorem rank_prefix_card (a b v : P) (R : Ranking P n) :
    (insert v (beforeSet R v (Branch a b))).card = branchPosition R a b v := by
  have absent : v ∉ beforeSet R v (Branch a b) := fun h => lt_irrefl _ (mem_beforeSet.mp h).2
  exact Finset.card_insert_of_notMem absent

/-- The earlier anchor covers its own inclusive downset. The later anchor
covers the union. This supplies the ordered anchor-rank hypothesis of
`weightedRankingGap_impossible` from static cardinalities. -/
theorem weightedAnchorRanks_of_downsets {a b u v : P} {size alpha beta : Nat}
    (unionSize : (pooledLower a b u ∪ pooledLower a b v).card = size)
    (firstDeficit : (pooledLower a b u).card + alpha = size)
    (secondDeficit : (pooledLower a b v).card + beta = size)
    (R : Ranking P n) :
    (size - alpha ≤ branchPosition R a b u ∧ size ≤ branchPosition R a b v) ∨
      (size ≤ branchPosition R a b u ∧ size - beta ≤ branchPosition R a b v) := by
  have firstRank : (pooledLower a b u).card ≤ branchPosition R a b u :=
    (Finset.card_le_card (lower_subset_rank_prefix R le_rfl)).trans_eq (rank_prefix_card a b u R)
  have secondRank : (pooledLower a b v).card ≤ branchPosition R a b v :=
    (Finset.card_le_card (lower_subset_rank_prefix R le_rfl)).trans_eq (rank_prefix_card a b v R)
  rcases le_total (R.rank u) (R.rank v) with h | h
  · refine Or.inl ⟨by omega, ?_⟩
    rw [← unionSize, ← rank_prefix_card a b v R]
    exact Finset.card_le_card (Finset.union_subset
      (lower_subset_rank_prefix R h) (lower_subset_rank_prefix R le_rfl))
  · refine Or.inr ⟨?_, by omega⟩
    rw [← unionSize, ← rank_prefix_card a b u R]
    exact Finset.card_le_card (Finset.union_subset
      (lower_subset_rank_prefix R le_rfl) (lower_subset_rank_prefix R h))

#print axioms weightedAnchorRanks_of_downsets

end
end WidthThree.WeightedLowAnchors
