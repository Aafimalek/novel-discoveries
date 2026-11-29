import GateBounds

/-!
# Propagation of low labels through every cut of an exclusive branch

Fix a finite poset `P`, two labels `a b` with `¬ b ≤ a`, `¬ a < b`, and every
strict predecessor of `a` strictly below `b`. Counts are over `Ranking P n`;
for `n = Fintype.card P` these are exactly the linear extensions of `P`.
Write `t` for the number of rankings and `c z` for the number of rankings in
which `a` precedes `z`. A label is *low* if `3 * c z < t`, *high* if
`2 * t < 3 * c z`, and *balanced* otherwise.

The main theorem `exists_balanced_of_cut_certificates` says: if `2 * c b ≤ t`,
the branch is dominated by at most two labels `m₁ m₂`, and every proper branch
ideal containing `b` admits a static cut certificate, then some branch label is
balanced with `a`. Certificates are purely static: they mention only
cardinalities of downsets and gate sets in the poset, never rankings.

This does not prove the 1/3–2/3 conjecture. It reduces the conclusion for one
good pair and its branch to the certificate hypothesis at every cut.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

/-- A downward-closed set of branch labels. -/
structure BranchIdeal (a b : P) (D : Finset P) : Prop where
  sub : ∀ z ∈ D, Branch a b z
  down : ∀ z w, Branch a b z → w ∈ D → z ≤ w → z ∈ D

/-- Size of the union of the two inclusive anchor downsets. -/
def unionSize (a b u v : P) : Nat := (pooledLower a b u ∪ pooledLower a b v).card

/-- Credit deficit of the first anchor: `unionSize - |D(u)|`. -/
def deficit (a b u v : P) : Nat := unionSize a b u v - (pooledLower a b u).card

/-- One-head certificate at the ideal `D`: a head outside `D` and two (possibly
equal) anchors in `D` whose exact pair credit covers the head gate. -/
def SingleCertificate (a b : P) (D : Finset P) : Prop :=
  ∃ x u v : P, Branch a b x ∧ x ∉ D ∧ u ∈ D ∧ v ∈ D ∧
    (pooledUpper a b x).card ≤
      min (pooledLower a b u).card (pooledLower a b v).card + unionSize a b u v

/-- Two-head weighted certificate at the ideal `D`: distinct heads outside `D`,
head weights `p q`, and anchors in `D` with clipped weights `(beta, alpha)`. The
two head inequalities cover the two possible orders of the heads. -/
def WeightedCertificate (a b : P) (D : Finset P) : Prop :=
  ∃ x y u v : P, ∃ p q : Nat,
    Branch a b x ∧ Branch a b y ∧ x ≠ y ∧ x ∉ D ∧ y ∉ D ∧ u ∈ D ∧ v ∈ D ∧ 0 < p + q ∧
    0 < deficit a b u v + deficit a b v u ∧
    (deficit a b u v + deficit a b v u) *
        (p * (earlierGate a b x y).card + q * (pooledUpper a b y).card) +
      2 * (p + q) * (deficit a b u v * deficit a b v u) ≤
      2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v) ∧
    (deficit a b u v + deficit a b v u) *
        (p * (pooledUpper a b x).card + q * (earlierGate a b y x).card) +
      2 * (p + q) * (deficit a b u v * deficit a b v u) ≤
      2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v)

def CutCertificate (a b : P) (D : Finset P) : Prop :=
  SingleCertificate a b D ∨ WeightedCertificate a b D

omit [DecidableEq P] in
/-- Counts of `a` preceding a label are monotone in the poset. -/
theorem comparisonCount_mono {a z w : P} (h : z ≤ w) :
    jointComparisonCount (n := n) a z ≤ jointComparisonCount (n := n) a w := by
  apply Nat.card_le_card_of_injective
    (fun R : {R : Ranking P n // R.rank a < R.rank z} =>
      (⟨R.val, R.property.trans_le (R.val.mono.monotone h)⟩ :
        {R : Ranking P n // R.rank a < R.rank w}))
  intro R T e
  exact Subtype.ext (congrArg (fun s => s.1) e)

private theorem card_le_three {γ : Type*} [Finite γ] (E F : γ → Prop) :
    Nat.card γ ≤ Nat.card {r // E r} + Nat.card {r // F r} +
      Nat.card {r // ¬ E r ∧ ¬ F r} := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Fintype.card_subtype]
  calc
    Fintype.card γ = (Finset.univ : Finset γ).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.filter E ∪ Finset.univ.filter F ∪
          Finset.univ.filter (fun r => ¬ E r ∧ ¬ F r)).card := by
      apply Finset.card_le_card
      intro r _
      by_cases hE : E r <;> by_cases hF : F r <;> simp [hE, hF]
    _ ≤ _ := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)

omit [DecidableEq P] in
private theorem bin_le_zero (a b : P) (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b) :
    ∀ k, Nat.card (Bin a b k n) ≤ Nat.card (Bin a b 0 n)
  | 0 => le_rfl
  | k + 1 => (natCard_bin_succ_le a b hba hd k).trans (bin_le_zero a b hba hd k)

omit [DecidableEq P] in
/-- Final cut: the rankings are covered by `a` preceding one of the two
dominating labels or by the whole branch preceding `a`, and the latter event
is no more frequent than `a` preceding `b`. -/
theorem ranking_card_le_final_cut {a b m₁ m₂ : P}
    (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b) (hb : Branch a b b)
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂) :
    Nat.card (Ranking P n) ≤ jointComparisonCount (n := n) a m₁ +
      jointComparisonCount (n := n) a m₂ + jointComparisonCount (n := n) a b := by
  classical
  have split := card_le_three (fun R : Ranking P n => R.rank a < R.rank m₁)
    (fun R : Ranking P n => R.rank a < R.rank m₂)
  let N := (Finset.univ.filter (Branch a b)).card
  have ne (m : P) (hm : Branch a b m) : m ≠ a := fun e => hba (e ▸ hm.1)
  have late : Nat.card {R : Ranking P n // ¬ R.rank a < R.rank m₁ ∧ ¬ R.rank a < R.rank m₂} ≤
      Nat.card (Bin a b N n) := by
    apply Nat.card_le_card_of_injective
      (fun R => (⟨R.val, by
        congr 1
        ext z
        rw [mem_beforeSet]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · intro hz
          refine ⟨hz, ?_⟩
          have below (m : P) (hm : Branch a b m) (hnot : ¬ R.val.rank a < R.val.rank m)
              (hzm : z ≤ m) : R.val.rank z < R.val.rank a :=
            (R.val.mono.monotone hzm).trans_lt (lt_of_le_of_ne (not_lt.mp hnot)
              (fun e => ne m hm (R.val.inj e)))
          rcases maxima z hz with h | h
          · exact below m₁ hm₁ R.property.1 h
          · exact below m₂ hm₂ R.property.2 h⟩ : Bin a b N n))
    intro R T e
    exact Subtype.ext (congrArg (fun s => s.1) e)
  have first : Nat.card (Bin a b 0 n) ≤ jointComparisonCount (n := n) a b := by
    apply Nat.card_le_card_of_injective
      (fun R : Bin a b 0 n => (⟨R.val, by
        have empty := Finset.card_eq_zero.mp R.property
        have notBefore : ¬ R.val.rank b < R.val.rank a := fun h =>
          (Finset.notMem_empty b) (empty ▸ mem_beforeSet.mpr ⟨hb, h⟩)
        exact lt_of_le_of_ne (not_lt.mp notBefore) (fun e => hba (R.val.inj e ▸ le_rfl))⟩ :
          {R : Ranking P n // R.rank a < R.rank b}))
    intro R T e
    exact Subtype.ext (congrArg (fun s => s.1) e)
  have chain := bin_le_zero (n := n) a b hba hd N
  have e₁ : Nat.card {R : Ranking P n // R.rank a < R.rank m₁} =
      jointComparisonCount (n := n) a m₁ := rfl
  have e₂ : Nat.card {R : Ranking P n // R.rank a < R.rank m₂} =
      jointComparisonCount (n := n) a m₂ := rfl
  rw [e₁, e₂] at split
  omega

/-- Single-head certificates contradict a high head with two low anchors. -/
theorem single_certificate_false {a b x u v : P}
    (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b)
    (hx : Branch a b x) (hu : Branch a b u) (hv : Branch a b v)
    (budget : (pooledUpper a b x).card ≤
      min (pooledLower a b u).card (pooledLower a b v).card + unionSize a b u v)
    (high : 2 * Nat.card (Ranking P n) < 3 * jointComparisonCount (n := n) a x)
    (lowu : 3 * jointComparisonCount (n := n) a u < Nat.card (Ranking P n))
    (lowv : 3 * jointComparisonCount (n := n) a v < Nat.card (Ranking P n)) : False := by
  have pointwise : ∀ R : Ranking P n, branchPosition R a b x + branchPosition R a b x ≤
      2 * (branchPosition R a b u + branchPosition R a b v) := by
    intro R
    have h₁ := branchPosition_le_gate R hx
    have h₂ := anchorSum_ge a b u v R
    unfold unionSize at budget
    omega
  have counts := jointComparisonCount_of_branchRankSum hba hd hx hx hu hv pointwise
  omega

/-- Weighted two-head certificates contradict two high heads with two low
anchors. -/
theorem weighted_certificate_false {a b x y u v : P} {p q : Nat}
    (hba : ¬ b ≤ a) (hd : ∀ z, z < a → z < b)
    (hx : Branch a b x) (hy : Branch a b y) (hu : Branch a b u) (hv : Branch a b v)
    (hxy : x ≠ y) (headsPos : 0 < p + q)
    (anchorsPos : 0 < deficit a b u v + deficit a b v u)
    (first : (deficit a b u v + deficit a b v u) *
        (p * (earlierGate a b x y).card + q * (pooledUpper a b y).card) +
      2 * (p + q) * (deficit a b u v * deficit a b v u) ≤
      2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v))
    (second : (deficit a b u v + deficit a b v u) *
        (p * (pooledUpper a b x).card + q * (earlierGate a b y x).card) +
      2 * (p + q) * (deficit a b u v * deficit a b v u) ≤
      2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v))
    (highx : 2 * Nat.card (Ranking P n) < 3 * jointComparisonCount (n := n) a x)
    (highy : 2 * Nat.card (Ranking P n) < 3 * jointComparisonCount (n := n) a y)
    (lowu : 3 * jointComparisonCount (n := n) a u < Nat.card (Ranking P n))
    (lowv : 3 * jointComparisonCount (n := n) a v < Nat.card (Ranking P n)) : False := by
  have uIn : u ∈ pooledLower a b u := mem_pooledLower'.mpr ⟨hu, le_rfl⟩
  have hLu := card_lower_le_union_left a b u v
  have hLv := card_lower_le_union_right a b u v
  have uPos : 0 < (pooledLower a b u).card := Finset.card_pos.mpr ⟨u, uIn⟩
  have unionComm : unionSize a b v u = unionSize a b u v := by
    unfold unionSize
    rw [Finset.union_comm]
  have defv : deficit a b v u = unionSize a b u v - (pooledLower a b v).card := by
    unfold deficit
    rw [unionComm]
  have anchors : ∀ R : Ranking P n,
      (unionSize a b u v - deficit a b u v ≤ branchPosition R a b u ∧
          unionSize a b u v ≤ branchPosition R a b v) ∨
        (unionSize a b u v ≤ branchPosition R a b u ∧
          unionSize a b u v - deficit a b v u ≤ branchPosition R a b v) :=
    fun R => weightedAnchorRanks_of_downsets rfl
      (by unfold deficit unionSize; omega) (by rw [defv]; unfold unionSize; omega) R
  have heads : ∀ R : Ranking P n,
      (deficit a b u v + deficit a b v u) *
          (p * branchPosition R a b x + q * branchPosition R a b y) +
        2 * (p + q) * (deficit a b u v * deficit a b v u) ≤
        2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v) := by
    intro R
    rcases weightedHeads_of_gates R p q hxy hx hy with h | h
    · exact (Nat.add_le_add_right
        (Nat.mul_le_mul_left (deficit a b u v + deficit a b v u) h) _).trans first
    · exact (Nat.add_le_add_right
        (Nat.mul_le_mul_left (deficit a b u v + deficit a b v u) h) _).trans second
  exact weightedRankingGap_impossible (unionSize a b u v) (deficit a b u v)
    (deficit a b v u) p q hba hd hx hy hu hv
    (by unfold unionSize; omega) (by unfold deficit; omega) (by rw [defv]; omega)
    anchorsPos headsPos anchors heads ⟨highx, highy, lowu, lowv⟩

/-- **Full propagation through the branch.** Assume the good-pair hypotheses,
`Pr(a < b) ≤ 1/2`, two (possibly equal) branch labels dominating the branch,
and a static cut certificate at every proper branch ideal containing `b`.
Then some branch label is balanced with `a`. -/
theorem exists_balanced_of_cut_certificates {a b m₁ m₂ : P}
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (half : 2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n))
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (certificates : ∀ D : Finset P, BranchIdeal a b D → b ∈ D →
      (∃ z, Branch a b z ∧ z ∉ D) → CutCertificate a b D) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) := by
  classical
  by_contra none
  have split : ∀ z, Branch a b z →
      3 * jointComparisonCount (n := n) a z < Nat.card (Ranking P n) ∨
      2 * Nat.card (Ranking P n) < 3 * jointComparisonCount (n := n) a z := by
    intro z hz
    by_cases h : Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z
    · exact Or.inr (Nat.lt_of_not_le fun h' => none ⟨z, hz, h, h'⟩)
    · exact Or.inl (Nat.lt_of_not_le h)
  let D := Finset.univ.filter
    (fun z => Branch a b z ∧ 3 * jointComparisonCount (n := n) a z < Nat.card (Ranking P n))
  have memD (z : P) : z ∈ D ↔
      Branch a b z ∧ 3 * jointComparisonCount (n := n) a z < Nat.card (Ranking P n) := by
    simp [D]
  have high (z : P) (hz : Branch a b z) (out : z ∉ D) :
      2 * Nat.card (Ranking P n) < 3 * jointComparisonCount (n := n) a z :=
    (split z hz).resolve_left fun h => out ((memD z).mpr ⟨hz, h⟩)
  have low (z : P) (hz : z ∈ D) :
      3 * jointComparisonCount (n := n) a z < Nat.card (Ranking P n) := ((memD z).mp hz).2
  have branchD (z : P) (hz : z ∈ D) : Branch a b z := ((memD z).mp hz).1
  have ideal : BranchIdeal a b D := ⟨branchD, fun z w hz hw hzw =>
    (memD z).mpr ⟨hz, lt_of_le_of_lt (Nat.mul_le_mul_left 3 (comparisonCount_mono hzw)) (low w hw)⟩⟩
  have hb : Branch a b b := ⟨le_rfl, hab⟩
  have bD : b ∈ D := by
    by_contra out
    have := high b hb out
    omega
  by_cases proper : ∃ z, Branch a b z ∧ z ∉ D
  · rcases certificates D ideal bD proper with
      ⟨x, u, v, hx, xD, uD, vD, budget⟩ |
      ⟨x, y, u, v, p, q, hx, hy, hxy, xD, yD, uD, vD, headsPos, anchorsPos, first, second⟩
    · exact single_certificate_false hba hd hx (branchD u uD) (branchD v vD) budget
        (high x hx xD) (low u uD) (low v vD)
    · exact weighted_certificate_false hba hd hx hy (branchD u uD) (branchD v vD) hxy
        headsPos anchorsPos first second (high x hx xD) (high y hy yD) (low u uD) (low v vD)
  · have inD (z : P) (hz : Branch a b z) : z ∈ D := by
      by_contra out
      exact proper ⟨z, hz, out⟩
    have cover := ranking_card_le_final_cut (n := n) hba hd hb hm₁ hm₂ maxima
    have l₁ := low m₁ (inD m₁ hm₁)
    have l₂ := low m₂ (inD m₂ hm₂)
    have l₀ := low b bD
    omega

#print axioms comparisonCount_mono
#print axioms ranking_card_le_final_cut
#print axioms single_certificate_false
#print axioms weighted_certificate_false
#print axioms exists_balanced_of_cut_certificates

end
end WidthThree.BlockPropagation
