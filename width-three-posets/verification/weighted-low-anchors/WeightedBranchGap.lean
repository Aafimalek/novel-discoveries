import JointBranchOrderDraft
import WeightedGap

open scoped BigOperators

namespace WidthThree.WeightedLowAnchors

open JointPool

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] {n : Nat}

private theorem weightedCounts_on_positions
    {a b x y u v : P} (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b)
    (hx : Branch a b x) (hy : Branch a b y) (hu : Branch a b u) (hv : Branch a b v)
    (E : Ranking P n → Prop) (hi : BranchOrderInvariant a b E)
    {r s d e bound size alpha beta p q : Nat}
    (hr : r ≤ bound) (hs : s ≤ bound) (h₁ : d ≤ bound) (h₂ : e ≤ bound)
    (hrx : ∀ R, E R → branchPosition R a b x = r)
    (hsy : ∀ R, E R → branchPosition R a b y = s)
    (hdu : ∀ R, E R → branchPosition R a b u = d)
    (hev : ∀ R, E R → branchPosition R a b v = e)
    (sizePos : 0 < size) (alphaLe : alpha ≤ size) (betaLe : beta ≤ size)
    (anchors : (size - alpha ≤ d ∧ size ≤ e) ∨ (size ≤ d ∧ size - beta ≤ e))
    (heads : (alpha + beta) * (p * r + q * s) + 2 * (p + q) * (alpha * beta)
      ≤ 2 * (p + q) * ((alpha + beta) * size)) :
    (alpha + beta) *
      (p * countJoint (fun R => E R ∧ R.rank a < R.rank x) +
       q * countJoint (fun R => E R ∧ R.rank a < R.rank y)) ≤
    2 * (p + q) *
      (beta * countJoint (fun R => E R ∧ R.rank a < R.rank u) +
       alpha * countJoint (fun R => E R ∧ R.rank a < R.rank v)) := by
  let bins (k : Nat) := Nat.card (BinGiven a b k E)
  let ls := seqBins bins 0 bound
  have eq (k : Nat) (hk : k ≤ bound) : jointCondPrefix a b E k = prefixCount k ls := by
    simpa [ls, bins, jointCondPrefix_zero a b E] using
      prefix_eq_offset_seqBins bins (jointCondPrefix a b E) (jointCondPrefix_succ a b E) 0 k bound hk
  rw [jointBefore_eq_condPrefix_of_constant hba hx E r hrx,
    jointBefore_eq_condPrefix_of_constant hba hy E s hsy,
    jointBefore_eq_condPrefix_of_constant hba hu E d hdu,
    jointBefore_eq_condPrefix_of_constant hba hv E e hev,
    eq r hr, eq s hs, eq d h₁, eq e h₂]
  exact weighted_anchor_prefix_counts size alpha beta p q r s d e sizePos alphaLe betaLe
    anchors heads ls (seqBins_antitone bins (fun k => natCard_binGiven_succ_le a b hba hd k E hi) 0 bound)

/-- Transfer the optimal anchor weights to uniform counts over actual
finite-poset rankings, using the good-pair swap and four rank positions. -/
theorem weightedComparisonCount_of_anchor_budget
    {a b x y u v : P} (size alpha beta p q : Nat)
    (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b)
    (hx : Branch a b x) (hy : Branch a b y) (hu : Branch a b u) (hv : Branch a b v)
    (sizePos : 0 < size) (alphaLe : alpha ≤ size) (betaLe : beta ≤ size)
    (anchors : ∀ R : Ranking P n,
      (size - alpha ≤ branchPosition R a b u ∧ size ≤ branchPosition R a b v) ∨
      (size ≤ branchPosition R a b u ∧ size - beta ≤ branchPosition R a b v))
    (heads : ∀ R : Ranking P n,
      (alpha + beta) * (p * branchPosition R a b x + q * branchPosition R a b y) +
        2 * (p + q) * (alpha * beta) ≤ 2 * (p + q) * ((alpha + beta) * size)) :
    (alpha + beta) * (p * jointComparisonCount (n := n) a x + q * jointComparisonCount (n := n) a y) ≤
      2 * (p + q) * (beta * jointComparisonCount (n := n) a u + alpha * jointComparisonCount (n := n) a v) := by
  classical
  let m := Fintype.card P + 2
  have hbnd (R : Ranking P n) (z : P) : branchPosition R a b z < m := by
    have h := Finset.card_le_univ (beforeSet R z (Branch a b))
    unfold branchPosition m
    omega
  let Tag := Fin m × Fin m × Fin m × Fin m
  let f (R : Ranking P n) : Tag :=
    ⟨⟨_, hbnd R x⟩, ⟨_, hbnd R y⟩, ⟨_, hbnd R u⟩, ⟨_, hbnd R v⟩⟩
  have invariant (t : Tag) : BranchOrderInvariant a b (fun R => f R = t) := by
    intro R T h hRt
    have hf : f R = f T := by
      exact Prod.ext (Fin.ext (branchPosition_invariant hx h)) (Prod.ext
        (Fin.ext (branchPosition_invariant hy h)) (Prod.ext
        (Fin.ext (branchPosition_invariant hu h)) (Fin.ext (branchPosition_invariant hv h))))
    exact hf.symm.trans hRt
  let N (z : P) (t : Tag) := countJoint (fun R : Ranking P n => f R = t ∧ R.rank a < R.rank z)
  have partition (z : P) : jointComparisonCount (n := n) a z = ∑ t : Tag, N z t := by
    change countJoint (fun R : Ranking P n => R.rank a < R.rank z) = _
    rw [jointPartition _ f]
    apply Finset.sum_congr rfl
    intro t _
    exact countJoint_iff fun _ => and_comm
  have localCounts (t : Tag) : (alpha + beta) * (p * N x t + q * N y t) ≤
      2 * (p + q) * (beta * N u t + alpha * N v t) := by
    by_cases present : ∃ R, f R = t
    · obtain ⟨R, hR⟩ := present
      subst t
      exact weightedCounts_on_positions hba hd hx hy hu hv (fun T => f T = f R)
        (invariant (f R)) (hbnd R x).le (hbnd R y).le (hbnd R u).le (hbnd R v).le
        (fun _ h => congrArg (fun z => z.1.val) h)
        (fun _ h => congrArg (fun z => z.2.1.val) h)
        (fun _ h => congrArg (fun z => z.2.2.1.val) h)
        (fun _ h => congrArg (fun z => z.2.2.2.val) h)
        sizePos alphaLe betaLe (anchors R) (heads R)
    · have zero (z : P) : N z t = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun R => present ⟨R.val, R.property.1⟩⟩)
      simp only [zero, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
  simpa only [partition, Nat.mul_add, Finset.mul_sum, Finset.sum_add_distrib] using
    Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => localCounts t)

/-- The four strict low/high comparison conditions contradict the weighted
rank budget for a finite poset with the good-pair predecessor condition. -/
theorem weightedRankingGap_impossible
    {a b x y u v : P} (size alpha beta p q : Nat)
    (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b)
    (hx : Branch a b x) (hy : Branch a b y) (hu : Branch a b u) (hv : Branch a b v)
    (sizePos : 0 < size) (alphaLe : alpha ≤ size) (betaLe : beta ≤ size)
    (anchorsPos : 0 < alpha + beta) (headsPos : 0 < p + q)
    (anchors : ∀ R : Ranking P n,
      (size - alpha ≤ branchPosition R a b u ∧ size ≤ branchPosition R a b v) ∨
      (size ≤ branchPosition R a b u ∧ size - beta ≤ branchPosition R a b v))
    (heads : ∀ R : Ranking P n,
      (alpha + beta) * (p * branchPosition R a b x + q * branchPosition R a b y) +
        2 * (p + q) * (alpha * beta) ≤ 2 * (p + q) * ((alpha + beta) * size)) :
    let t := Nat.card (Ranking P n)
    ¬ (2 * t < 3 * jointComparisonCount (n := n) a x ∧
       2 * t < 3 * jointComparisonCount (n := n) a y ∧
       3 * jointComparisonCount (n := n) a u < t ∧
       3 * jointComparisonCount (n := n) a v < t) := by
  intro t gap
  have counts := weightedComparisonCount_of_anchor_budget size alpha beta p q
    hba hd hx hy hu hv sizePos alphaLe betaLe anchors heads
  exact weighted_gap_impossible beta alpha p q t _ _ _ _
    (by simpa only [Nat.add_comm beta alpha] using anchorsPos)
    headsPos gap.1 gap.2.1 gap.2.2.1 gap.2.2.2
    (by simpa only [Nat.add_comm beta alpha] using counts)

#print axioms weightedComparisonCount_of_anchor_budget
#print axioms weightedRankingGap_impossible

end
end WidthThree.WeightedLowAnchors
