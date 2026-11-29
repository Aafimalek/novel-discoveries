import CutPropagation

/-!
# The global step: which hypotheses of the cut-certificate theorem are automatic

`exists_balanced_of_cut_certificates` needs, for one pair `a b`:
`hba`, `hab` (incomparable), `hd` (every `z < a` has `z < b`), `half`
(`2 c b ≤ t`), two labels dominating the branch, and a cut certificate at
every proper branch ideal containing `b`.  This file proves:

* `exists_downset_twins`: a finite poset with an incomparable pair has an
  incomparable pair with identical strict downsets.
* `exists_good_pair_half`: hence some ordered pair satisfies `hba`, `hab`,
  `hd` *and* `half`.  (Incomparability, goodness and `half` can always be met
  simultaneously.)
* `branch_maxima_of_width_three`: in width at most three the branch of an
  incomparable pair is dominated by two labels, so `maxima` is automatic.
* `exists_balanced_of_cut_certificates_weak`: `half` may be weakened to
  `3 c b ≤ 2 t`.
* `singleCertificate_of_chain_branch`: when the branch is a chain every proper
  ideal has a single-head certificate (`exists_balanced_of_chain_branch`).
* `GlobalCertificateReduction`: the global statement; it implies the width-three
  1/3–2/3 statement (`widthThreeConjecture_of_reduction`).  Its version with a
  "some pair is balanced" escape clause is *equivalent* to that statement
  (`reductionOrBalanced_iff`), so it is not a reduction.

Only the certificate hypothesis remains open; it is not proved here.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

section Order

variable {P : Type*} [PartialOrder P]

/-- Width at most three: every antichain has at most three elements. -/
def WidthAtMostThree (P : Type*) [PartialOrder P] : Prop :=
  ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ 3

/-- Some two labels are incomparable (the poset is not a chain). -/
def NotChain (P : Type*) [PartialOrder P] : Prop :=
  ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x

/-- An incomparable pair with identical strict downsets. -/
theorem exists_downset_twins [Finite P] (h : NotChain P) :
    ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ∀ z, z < a ↔ z < b := by
  obtain ⟨a, ⟨y, hy⟩, amin⟩ :=
    (wellFounded_lt (α := P)).has_min {x | ∃ y, ¬ x ≤ y ∧ ¬ y ≤ x} (by
      obtain ⟨x, y, hxy⟩ := h
      exact ⟨x, y, hxy⟩)
  obtain ⟨b, hb, bmin⟩ :=
    (wellFounded_lt (α := P)).has_min {w | ¬ a ≤ w ∧ ¬ w ≤ a} ⟨y, hy⟩
  refine ⟨a, b, hb.1, hb.2, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have comp : z ≤ b ∨ b ≤ z := by
      by_contra hc
      push Not at hc
      exact amin z ⟨b, fun h => hc.1 h, fun h => hc.2 h⟩ hz
    rcases comp with hzb | hbz
    · refine lt_of_le_of_ne hzb ?_
      rintro rfl
      exact hb.2 hz.le
    · exact absurd (hbz.trans hz.le) hb.2
  · have comp : a ≤ z ∨ z ≤ a := by
      by_contra hc
      push Not at hc
      exact bmin z ⟨fun h => hc.1 h, fun h => hc.2 h⟩ hz
    rcases comp with haz | hza
    · exact absurd (haz.trans hz.le) hb.1
    · refine lt_of_le_of_ne hza ?_
      rintro rfl
      exact hb.1 hz.le

/-- Every label above `b` that is not above `a` is incomparable with `a`. -/
theorem branch_incomparable {a b z : P} (hba : ¬ b ≤ a) (hz : Branch a b z) :
    ¬ a ≤ z ∧ ¬ z ≤ a := by
  refine ⟨fun h => ?_, fun h => hba (hz.1.trans h)⟩
  rcases lt_or_eq_of_le h with h | rfl
  · exact hz.2 h
  · exact hba hz.1

/-- Every branch label lies below a maximal branch label. -/
theorem exists_branch_top [Finite P] {a b z : P} (hz : Branch a b z) :
    ∃ m, Branch a b m ∧ z ≤ m ∧ ∀ w, Branch a b w → ¬ m < w := by
  obtain ⟨m, hm, mmax⟩ :=
    (wellFounded_gt (α := P)).has_min {w | Branch a b w ∧ z ≤ w} ⟨z, hz, le_rfl⟩
  exact ⟨m, hm.1, hm.2, fun w hw hmw => mmax w ⟨hw, hm.2.trans hmw.le⟩ hmw⟩

/-- **Two maxima in width three.** If `a, b` are incomparable and the poset has
width at most three, two branch labels dominate the branch. -/
theorem branch_maxima_of_width_three [Finite P] (width : WidthAtMostThree P)
    {a b : P} (hba : ¬ b ≤ a) (hab : ¬ a < b) :
    ∃ m₁ m₂, Branch a b m₁ ∧ Branch a b m₂ ∧
      ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂ := by
  classical
  have hb : Branch a b b := ⟨le_rfl, hab⟩
  obtain ⟨m₁, h₁, -, max₁⟩ := exists_branch_top hb
  by_cases all : ∀ z, Branch a b z → z ≤ m₁
  · exact ⟨m₁, m₁, h₁, h₁, fun z hz => Or.inl (all z hz)⟩
  push Not at all
  obtain ⟨z, hz, hzm⟩ := all
  obtain ⟨m₂, h₂, zm₂, max₂⟩ := exists_branch_top hz
  refine ⟨m₁, m₂, h₁, h₂, fun w hw => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨m₃, h₃, wm₃, max₃⟩ := exists_branch_top hw
  have tops (p q : P) (hp : Branch a b p) (hq : Branch a b q)
      (pmax : ∀ w, Branch a b w → ¬ p < w) (hpq : p ≠ q) : ¬ p ≤ q :=
    fun h => pmax q hq (lt_of_le_of_ne h hpq)
  have n12 : m₁ ≠ m₂ := fun e => hzm (e ▸ zm₂)
  have n13 : m₁ ≠ m₃ := fun e => hc.1 (e ▸ wm₃)
  have n23 : m₂ ≠ m₃ := fun e => hc.2 (e ▸ wm₃)
  have i₁ := branch_incomparable hba h₁
  have i₂ := branch_incomparable hba h₂
  have i₃ := branch_incomparable hba h₃
  have na1 : a ≠ m₁ := fun e => i₁.1 (e ▸ le_rfl)
  have na2 : a ≠ m₂ := fun e => i₂.1 (e ▸ le_rfl)
  have na3 : a ≠ m₃ := fun e => i₃.1 (e ▸ le_rfl)
  have f12 := tops m₁ m₂ h₁ h₂ max₁ n12
  have f21 := tops m₂ m₁ h₂ h₁ max₂ n12.symm
  have f13 := tops m₁ m₃ h₁ h₃ max₁ n13
  have f31 := tops m₃ m₁ h₃ h₁ max₃ n13.symm
  have f23 := tops m₂ m₃ h₂ h₃ max₂ n23
  have f32 := tops m₃ m₂ h₃ h₂ max₃ n23.symm
  have anti : IsAntichain (· ≤ ·) (({a, m₁, m₂, m₃} : Finset P) : Set P) := by
    intro p hp q hq hpq
    show ¬ p ≤ q
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
      | exact (hpq rfl).elim
      | exact i₁.1 | exact i₁.2 | exact i₂.1 | exact i₂.2 | exact i₃.1 | exact i₃.2
      | exact f12 | exact f21 | exact f13 | exact f31 | exact f23 | exact f32
  have card : ({a, m₁, m₂, m₃} : Finset P).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [na1, na2, na3]),
      Finset.card_insert_of_notMem (by simp [n12, n13]),
      Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton]
  have := width _ anti
  omega

end Order

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

private theorem card_add_card_le' {γ : Type*} [Finite γ] (E F : γ → Prop)
    (disj : ∀ r, E r → ¬ F r) :
    Nat.card {r // E r} + Nat.card {r // F r} ≤ Nat.card γ := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun r _ hE => disj r hE)]
  exact Finset.card_le_univ _

omit [DecidableEq P] in
/-- `c(a,b) + c(b,a) ≤ t`. -/
theorem comparisonCount_add_le (a b : P) :
    jointComparisonCount (n := n) a b + jointComparisonCount (n := n) b a ≤
      Nat.card (Ranking P n) :=
  card_add_card_le' (fun R : Ranking P n => R.rank a < R.rank b)
    (fun R : Ranking P n => R.rank b < R.rank a) (fun _ h h' => lt_asymm h h')

omit [DecidableEq P] in
/-- **A good pair with `Pr(a<b) ≤ 1/2` always exists** in a finite poset that is
not a chain: take downset twins and orient them. -/
theorem exists_good_pair_half (h : NotChain P) :
    ∃ a b : P, ¬ b ≤ a ∧ ¬ a < b ∧ (∀ z, z < a → z < b) ∧
      2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n) := by
  obtain ⟨a, b, hab, hba, twins⟩ := exists_downset_twins h
  have sum := comparisonCount_add_le (n := n) a b
  by_cases hc : 2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n)
  · exact ⟨a, b, hba, fun h => hab h.le, fun z hz => (twins z).mp hz, hc⟩
  · exact ⟨b, a, hab, fun h => hba h.le, fun z hz => (twins z).mpr hz, by omega⟩

/-- **Weakened half.** `exists_balanced_of_cut_certificates` with `half`
replaced by `3 c b ≤ 2 t`: if `b` itself is not low it is balanced. -/
theorem exists_balanced_of_cut_certificates_weak {a b m₁ m₂ : P}
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (weak : 3 * jointComparisonCount (n := n) a b ≤ 2 * Nat.card (Ranking P n))
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (certificates : ∀ D : Finset P, BranchIdeal a b D → b ∈ D →
      (∃ z, Branch a b z ∧ z ∉ D) → CutCertificate a b D) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) := by
  by_cases h : Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a b
  · exact ⟨b, ⟨le_rfl, hab⟩, h, weak⟩
  · exact exists_balanced_of_cut_certificates hba hab hd (by omega) hm₁ hm₂ maxima
      certificates

/-- **Width three: no maxima hypothesis.** -/
theorem exists_balanced_of_width_three (width : WidthAtMostThree P) {a b : P}
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (weak : 3 * jointComparisonCount (n := n) a b ≤ 2 * Nat.card (Ranking P n))
    (certificates : ∀ D : Finset P, BranchIdeal a b D → b ∈ D →
      (∃ z, Branch a b z ∧ z ∉ D) → CutCertificate a b D) :
    ∃ z, ¬ a ≤ z ∧ ¬ z ≤ a ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) := by
  obtain ⟨m₁, m₂, h₁, h₂, maxima⟩ := branch_maxima_of_width_three width hba hab
  obtain ⟨z, hz, lo, hi⟩ :=
    exists_balanced_of_cut_certificates_weak hba hab hd weak h₁ h₂ maxima certificates
  exact ⟨z, (branch_incomparable hba hz).1, (branch_incomparable hba hz).2, lo, hi⟩

/-- **Chain branches.** If the branch is totally ordered, every proper branch
ideal containing `b` has a single-head certificate. -/
theorem singleCertificate_of_chain_branch {a b : P}
    (chain : ∀ z w, Branch a b z → Branch a b w → z ≤ w ∨ w ≤ z)
    {D : Finset P} (ideal : BranchIdeal a b D) (bD : b ∈ D)
    (proper : ∃ z, Branch a b z ∧ z ∉ D) : SingleCertificate a b D := by
  classical
  obtain ⟨u, uD, umax⟩ := (wellFounded_gt (α := P)).has_min {w | w ∈ D} ⟨b, bD⟩
  obtain ⟨x, ⟨hx, xD⟩, xmin⟩ :=
    (wellFounded_lt (α := P)).has_min {w | Branch a b w ∧ w ∉ D} proper
  have lowerEq : pooledLower a b u = D := by
    ext z
    rw [mem_pooledLower']
    constructor
    · rintro ⟨hz, hzu⟩
      exact ideal.down z u hz uD hzu
    · intro hz
      refine ⟨ideal.sub z hz, ?_⟩
      rcases chain z u (ideal.sub z hz) (ideal.sub u uD) with h | h
      · exact h
      · rcases lt_or_eq_of_le h with h | rfl
        · exact absurd h (umax z hz)
        · exact le_rfl
  have upperSub : pooledUpper a b x ⊆ insert x D := by
    intro z hz
    rw [mem_pooledUpper'] at hz
    rw [Finset.mem_insert]
    rcases chain z x hz.1 hx with h | h
    · rcases lt_or_eq_of_le h with h | rfl
      · right
        by_contra zD
        exact xmin z ⟨hz.1, zD⟩ h
      · left
        rfl
    · rcases lt_or_eq_of_le h with h | rfl
      · exact absurd h hz.2
      · left
        rfl
  have Dpos : 0 < D.card := Finset.card_pos.mpr ⟨b, bD⟩
  refine ⟨x, u, u, hx, xD, uD, uD, ?_⟩
  unfold unionSize
  rw [Finset.union_self, lowerEq, min_self]
  calc (pooledUpper a b x).card ≤ (insert x D).card := Finset.card_le_card upperSub
    _ ≤ D.card + 1 := Finset.card_insert_le x D
    _ ≤ D.card + D.card := by omega

/-- **Chain branches give a balanced label** (no width hypothesis). -/
theorem exists_balanced_of_chain_branch {a b : P}
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (weak : 3 * jointComparisonCount (n := n) a b ≤ 2 * Nat.card (Ranking P n))
    (chain : ∀ z w, Branch a b z → Branch a b w → z ≤ w ∨ w ≤ z) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) := by
  have hb : Branch a b b := ⟨le_rfl, hab⟩
  obtain ⟨m, hm, -, mmax⟩ := exists_branch_top hb
  refine exists_balanced_of_cut_certificates_weak hba hab hd weak hm hm
    (fun z hz => ?_) (fun D ideal bD proper =>
      Or.inl (singleCertificate_of_chain_branch chain ideal bD proper))
  rcases chain z m hz hm with h | h
  · exact Or.inl h
  · rcases lt_or_eq_of_le h with h | rfl
    · exact absurd h (mmax z hz)
    · exact Or.inl le_rfl

end

/-! ## The global statements -/

/-- Some incomparable pair is balanced, counted over linear extensions
(`Ranking P (Fintype.card P)`). -/
def HasBalancedPair (P : Type*) [PartialOrder P] [Fintype P] : Prop :=
  ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x ∧
    Nat.card (Ranking P (Fintype.card P)) ≤
      3 * jointComparisonCount (n := Fintype.card P) x y ∧
    3 * jointComparisonCount (n := Fintype.card P) x y ≤
      2 * Nat.card (Ranking P (Fintype.card P))

/-- The 1/3–2/3 statement for width at most three (open; not proved here). -/
def WidthThreeConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P],
    WidthAtMostThree P → NotChain P → HasBalancedPair P

/-- The hypotheses of the cut-certificate theorem for one ordered pair, with the
weakened `3 c b ≤ 2 t`. -/
def CertifiedGoodPair (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] (a b : P) :
    Prop :=
  ¬ b ≤ a ∧ ¬ a < b ∧ (∀ z, z < a → z < b) ∧
    3 * jointComparisonCount (n := Fintype.card P) a b ≤
      2 * Nat.card (Ranking P (Fintype.card P)) ∧
    ∀ D : Finset P, BranchIdeal a b D → b ∈ D →
      (∃ z, Branch a b z ∧ z ∉ D) → CutCertificate a b D

/-- **The global reduction** (open): every width-three poset that is not a
chain has a certified good pair. -/
def GlobalCertificateReduction : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
    WidthAtMostThree P → NotChain P → ∃ a b : P, CertifiedGoodPair P a b

/-- The version with an escape clause, as first phrased. -/
def GlobalReductionOrBalanced : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
    WidthAtMostThree P → NotChain P →
      HasBalancedPair P ∨ ∃ a b : P, CertifiedGoodPair P a b

theorem hasBalancedPair_of_certifiedGoodPair {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] (width : WidthAtMostThree P) {a b : P}
    (h : CertifiedGoodPair P a b) : HasBalancedPair P := by
  obtain ⟨hba, hab, hd, weak, certificates⟩ := h
  obtain ⟨z, h₁, h₂, lo, hi⟩ :=
    exists_balanced_of_width_three (n := Fintype.card P) width hba hab hd weak certificates
  exact ⟨a, z, h₁, h₂, lo, hi⟩

/-- The global reduction implies the width-three statement. -/
theorem widthThreeConjecture_of_reduction (h : GlobalCertificateReduction) :
    WidthThreeConjecture := by
  intro P _ _ width nc
  classical
  obtain ⟨a, b, hab⟩ := h P width nc
  exact hasBalancedPair_of_certifiedGoodPair width hab

/-- With the escape clause the statement is *equivalent* to the conjecture, so
it is not a reduction. -/
theorem reductionOrBalanced_iff : GlobalReductionOrBalanced ↔ WidthThreeConjecture := by
  constructor
  · intro h P _ _ width nc
    classical
    rcases h P width nc with hb | ⟨a, b, hab⟩
    · exact hb
    · exact hasBalancedPair_of_certifiedGoodPair width hab
  · intro h P _ _ _ width nc
    exact Or.inl (h P width nc)

#print axioms exists_downset_twins
#print axioms branch_incomparable
#print axioms exists_branch_top
#print axioms branch_maxima_of_width_three
#print axioms comparisonCount_add_le
#print axioms exists_good_pair_half
#print axioms exists_balanced_of_cut_certificates_weak
#print axioms exists_balanced_of_width_three
#print axioms singleCertificate_of_chain_branch
#print axioms exists_balanced_of_chain_branch
#print axioms hasBalancedPair_of_certifiedGoodPair
#print axioms widthThreeConjecture_of_reduction
#print axioms reductionOrBalanced_iff

end WidthThree.BlockPropagation
