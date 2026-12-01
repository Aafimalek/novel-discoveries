import GlobalReduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Single certificates at a cut, in closed form

For a proper branch ideal `D` and a branch label `x ∉ D`, the gate
`pooledUpper a b x` contains all of `D`, so a `SingleCertificate` is only about
the labels **outside** `D` that are not above `x`:

    outsideGate a b x D = {z ∈ branch \ D : ¬ x < z}.

* `card_pooledUpper_eq`: `|pooledUpper x| = |D| + |outsideGate x D|`;
* `outsideGate_le_of_singleCertificate`: a single certificate at `D` gives a
  head `x` and an anchor `u ∈ D` with `|outsideGate x D| ≤ |pooledLower u|`;
* `singleCertificate_of_outsideGate_le`: conversely, anchors `u, v ∈ D`
  covering `D` and a head with `|outsideGate x D| ≤ min |L u| |L v|` give one;
* `singleCertificate_iff_of_top`: **if `D` has a top element**, a single
  certificate exists iff some head `x` outside `D` has
  `|outsideGate x D| ≤ |D|`.

At a fork cut with minimal outside labels `x ≠ y`, `outsideGate x D` is `x`
together with the outside labels incomparable to `x`, so it has at least two
elements (it contains `y`). With `D = {b}` this gives no single certificate,
consistent with `not_cutCertificate_bottom_fork`.

For weighted certificates, with `outsideEarlier a b x y D = earlierGate a b x y \ D`:

* `outside_of_weightedCertificate`: a weighted certificate gives heads `x ≠ y`
  and weights `p, q` with
  `p |outsideEarlier x y| + q |outsideGate y| ≤ (p + q) |D|` and
  `p |outsideGate x| + q |outsideEarlier y x| ≤ (p + q) |D|`;
* `weightedCertificate_of_top`: conversely, if `D` has a top `u ≠ b`, these two
  inequalities give a weighted certificate (anchors `u` and `b`);
* `cutCertificate_iff_of_top`: hence, at a cut with a top `u ≠ b`,
  `CutCertificate` is equivalent to a closed condition on the integers `|D|`,
  `|outsideGate|` and `|outsideEarlier|`.

Eliminating `p/(p+q)` (done in `fork-symbolic.py`, not in Lean): with
`d = |D|`, `g_x = |outsideGate x|`, `e_xy = |outsideEarlier x y|`, a cut with a
top `u ≠ b` is certified iff some `g_x ≤ d`, or some heads `x ≠ y` have
`e_xy < d`, `e_yx < d` and `(g_x - d)(g_y - d) ≤ (d - e_xy)(d - e_yx)`.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]

/-- Branch labels outside `D` that are not above `x`. -/
noncomputable def outsideGate (a b x : P) (D : Finset P) : Finset P := pooledUpper a b x \ D

omit [DecidableEq P] in
theorem subset_pooledUpper {a b x : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (hx : Branch a b x) (xD : x ∉ D) : D ⊆ pooledUpper a b x := by
  intro z hz
  rw [mem_pooledUpper']
  exact ⟨ideal.sub z hz, fun h => xD (ideal.down x z hx hz h.le)⟩

omit [DecidableEq P] in
theorem pooledLower_subset {a b u : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (hu : u ∈ D) : pooledLower a b u ⊆ D := by
  intro z hz
  rw [mem_pooledLower'] at hz
  exact ideal.down z u hz.1 hu hz.2

theorem card_pooledUpper_eq {a b x : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (hx : Branch a b x) (xD : x ∉ D) :
    (pooledUpper a b x).card = D.card + (outsideGate a b x D).card := by
  have := Finset.card_sdiff_add_card_eq_card (subset_pooledUpper ideal hx xD)
  unfold outsideGate
  omega

theorem unionSize_le {a b u v : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (hu : u ∈ D) (hv : v ∈ D) : unionSize a b u v ≤ D.card :=
  Finset.card_le_card (Finset.union_subset (pooledLower_subset ideal hu)
    (pooledLower_subset ideal hv))

/-- **Necessary condition.** A single certificate at `D` has a head whose
outside gate is no larger than the lower set of an anchor. -/
theorem outsideGate_le_of_singleCertificate {a b : P} {D : Finset P}
    (ideal : BranchIdeal a b D) (h : SingleCertificate a b D) :
    ∃ x u : P, Branch a b x ∧ x ∉ D ∧ u ∈ D ∧
      (outsideGate a b x D).card ≤ (pooledLower a b u).card := by
  obtain ⟨x, u, v, hx, xD, hu, hv, bound⟩ := h
  have e := card_pooledUpper_eq ideal hx xD
  have hU := unionSize_le ideal hu hv
  have hm := min_le_left (pooledLower a b u).card (pooledLower a b v).card
  exact ⟨x, u, hx, xD, hu, by omega⟩

/-- **Sufficient condition.** Anchors covering `D` and a head whose outside
gate is at most the smaller anchor lower set give a single certificate. -/
theorem singleCertificate_of_outsideGate_le {a b x u v : P} {D : Finset P}
    (ideal : BranchIdeal a b D) (hx : Branch a b x) (xD : x ∉ D) (hu : u ∈ D) (hv : v ∈ D)
    (cover : D ⊆ pooledLower a b u ∪ pooledLower a b v)
    (h : (outsideGate a b x D).card ≤
      min (pooledLower a b u).card (pooledLower a b v).card) :
    SingleCertificate a b D := by
  have e := card_pooledUpper_eq ideal hx xD
  have c := Finset.card_le_card cover
  refine ⟨x, u, v, hx, xD, hu, hv, ?_⟩
  unfold unionSize
  omega

/-- **Closed form for cuts with a top.** If `D` has a greatest element, a
single certificate at `D` exists iff some branch label `x ∉ D` has at most
`|D|` labels outside `D` that are not above it. -/
theorem singleCertificate_iff_of_top {a b u : P} {D : Finset P}
    (ideal : BranchIdeal a b D) (hu : u ∈ D) (top : ∀ z ∈ D, z ≤ u) :
    SingleCertificate a b D ↔
      ∃ x : P, Branch a b x ∧ x ∉ D ∧ (outsideGate a b x D).card ≤ D.card := by
  have cover : D ⊆ pooledLower a b u := fun z hz =>
    mem_pooledLower'.mpr ⟨ideal.sub z hz, top z hz⟩
  have eq : (pooledLower a b u).card = D.card :=
    le_antisymm (Finset.card_le_card (pooledLower_subset ideal hu)) (Finset.card_le_card cover)
  constructor
  · intro h
    obtain ⟨x, w, hx, xD, hw, bound⟩ := outsideGate_le_of_singleCertificate ideal h
    exact ⟨x, hx, xD, bound.trans (Finset.card_le_card (pooledLower_subset ideal hw))⟩
  · rintro ⟨x, hx, xD, bound⟩
    refine singleCertificate_of_outsideGate_le ideal hx xD hu hu
      (by rw [Finset.union_self]; exact cover) ?_
    rw [min_self, eq]
    exact bound

/-- At a fork cut, the outside gate of a minimal outside label `x` contains the
other minimal outside label `y` and `x` itself. -/
theorem two_le_outsideGate_of_fork {a b x y : P} {D : Finset P}
    (hx : Branch a b x) (hy : Branch a b y) (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (ymin : ∀ z, Branch a b z → z ∉ D → ¬ z < y) :
    2 ≤ (outsideGate a b x D).card := by
  have hxx : x ∈ outsideGate a b x D := by
    unfold outsideGate
    rw [Finset.mem_sdiff, mem_pooledUpper']
    exact ⟨⟨hx, lt_irrefl x⟩, xD⟩
  have hyy : y ∈ outsideGate a b x D := by
    unfold outsideGate
    rw [Finset.mem_sdiff, mem_pooledUpper']
    exact ⟨⟨hy, ymin x hx xD⟩, yD⟩
  have : ({x, y} : Finset P) ⊆ outsideGate a b x D := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxx
    · exact hyy
  have := Finset.card_le_card this
  rw [Finset.card_pair xy] at this
  exact this

/-! ## Weighted certificates at cuts with a top -/

/-- Branch labels outside `D` that are neither above `x` nor at or above `y`. -/
noncomputable def outsideEarlier (a b x y : P) (D : Finset P) : Finset P :=
  earlierGate a b x y \ D

theorem card_earlierGate_eq {a b x y : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (hx : Branch a b x) (hy : Branch a b y) (xD : x ∉ D) (yD : y ∉ D) :
    (earlierGate a b x y).card = D.card + (outsideEarlier a b x y D).card := by
  have sub : D ⊆ earlierGate a b x y := by
    intro z hz
    rw [mem_earlierGate]
    exact ⟨ideal.sub z hz, fun h => xD (ideal.down x z hx hz h.le),
      fun h => yD (ideal.down y z hy hz h)⟩
  have := Finset.card_sdiff_add_card_eq_card sub
  unfold outsideEarlier
  omega

/-- **Necessary condition for a weighted certificate.** The anchor credit
never exceeds `2 |D|`, so the head inequalities hold with `|D|` in place of the
credit, counting only labels outside `D`. -/
theorem outside_of_weightedCertificate {a b : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (h : WeightedCertificate a b D) :
    ∃ x y : P, ∃ p q : Nat, Branch a b x ∧ Branch a b y ∧ x ≠ y ∧ x ∉ D ∧ y ∉ D ∧ 0 < p + q ∧
      p * (outsideEarlier a b x y D).card + q * (outsideGate a b y D).card ≤
        (p + q) * D.card ∧
      p * (outsideGate a b x D).card + q * (outsideEarlier a b y x D).card ≤
        (p + q) * D.card := by
  obtain ⟨x, y, u, v, p, q, hx, hy, xy, xD, yD, hu, hv, pq, spos, h₁, h₂⟩ := h
  have hU := unionSize_le ideal hu hv
  refine ⟨x, y, p, q, hx, hy, xy, xD, yD, pq, ?_, ?_⟩
  · have eE := card_earlierGate_eq ideal hx hy xD yD
    have eU := card_pooledUpper_eq ideal hy yD
    have k : (deficit a b u v + deficit a b v u) *
        (p * (earlierGate a b x y).card + q * (pooledUpper a b y).card) ≤
        (deficit a b u v + deficit a b v u) * (2 * (p + q) * D.card) := by
      calc (deficit a b u v + deficit a b v u) *
            (p * (earlierGate a b x y).card + q * (pooledUpper a b y).card)
          ≤ (deficit a b u v + deficit a b v u) *
              (p * (earlierGate a b x y).card + q * (pooledUpper a b y).card) +
              2 * (p + q) * (deficit a b u v * deficit a b v u) := Nat.le_add_right _ _
        _ ≤ 2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v) := h₁
        _ ≤ 2 * (p + q) * ((deficit a b u v + deficit a b v u) * D.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
        _ = (deficit a b u v + deficit a b v u) * (2 * (p + q) * D.card) := by ring
    have k' := Nat.le_of_mul_le_mul_left k spos
    rw [eE, eU] at k'
    nlinarith
  · have eE := card_earlierGate_eq ideal hy hx yD xD
    have eU := card_pooledUpper_eq ideal hx xD
    have k : (deficit a b u v + deficit a b v u) *
        (p * (pooledUpper a b x).card + q * (earlierGate a b y x).card) ≤
        (deficit a b u v + deficit a b v u) * (2 * (p + q) * D.card) := by
      calc (deficit a b u v + deficit a b v u) *
            (p * (pooledUpper a b x).card + q * (earlierGate a b y x).card)
          ≤ (deficit a b u v + deficit a b v u) *
              (p * (pooledUpper a b x).card + q * (earlierGate a b y x).card) +
              2 * (p + q) * (deficit a b u v * deficit a b v u) := Nat.le_add_right _ _
        _ ≤ 2 * (p + q) * ((deficit a b u v + deficit a b v u) * unionSize a b u v) := h₂
        _ ≤ 2 * (p + q) * ((deficit a b u v + deficit a b v u) * D.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
        _ = (deficit a b u v + deficit a b v u) * (2 * (p + q) * D.card) := by ring
    have k' := Nat.le_of_mul_le_mul_left k spos
    rw [eE, eU] at k'
    nlinarith

/-- **Sufficient condition at a cut with a top.** If `D` has a greatest element
`u ≠ b`, the anchors `u` and `b` have credit exactly `2 |D|`, so the head
inequalities with `|D|` give a weighted certificate. -/
theorem weightedCertificate_of_top {a b u x y : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (bD : b ∈ D) (hu : u ∈ D) (top : ∀ z ∈ D, z ≤ u) (bu : b ≠ u)
    (hx : Branch a b x) (hy : Branch a b y) (xy : x ≠ y) (xD : x ∉ D) (yD : y ∉ D)
    {p q : Nat} (pq : 0 < p + q)
    (h₁ : p * (outsideEarlier a b x y D).card + q * (outsideGate a b y D).card ≤
      (p + q) * D.card)
    (h₂ : p * (outsideGate a b x D).card + q * (outsideEarlier a b y x D).card ≤
      (p + q) * D.card) :
    WeightedCertificate a b D := by
  have cover : D ⊆ pooledLower a b u := fun z hz =>
    mem_pooledLower'.mpr ⟨ideal.sub z hz, top z hz⟩
  have Lu : (pooledLower a b u).card = D.card :=
    le_antisymm (Finset.card_le_card (pooledLower_subset ideal hu)) (Finset.card_le_card cover)
  have bLu : pooledLower a b b ⊆ pooledLower a b u := by
    intro z hz
    rw [mem_pooledLower'] at hz ⊢
    exact ⟨hz.1, hz.2.trans (top b bD)⟩
  have union₁ : unionSize a b u b = D.card := by
    unfold unionSize
    rw [Finset.union_eq_left.mpr bLu, Lu]
  have union₂ : unionSize a b b u = D.card := by
    unfold unionSize
    rw [Finset.union_eq_right.mpr bLu, Lu]
  have Lb : (pooledLower a b b).card < D.card := by
    refine Finset.card_lt_card ⟨pooledLower_subset ideal bD, fun h => ?_⟩
    have := mem_pooledLower'.mp (h hu)
    exact bu (le_antisymm (top b bD) this.2)
  have d₁ : deficit a b u b = 0 := by
    unfold deficit
    rw [union₁, Lu, Nat.sub_self]
  have d₂ : deficit a b b u = D.card - (pooledLower a b b).card := by
    unfold deficit
    rw [union₂]
  have eE₁ := card_earlierGate_eq ideal hx hy xD yD
  have eE₂ := card_earlierGate_eq ideal hy hx yD xD
  have eU₁ := card_pooledUpper_eq ideal hx xD
  have eU₂ := card_pooledUpper_eq ideal hy yD
  refine ⟨x, y, u, b, p, q, hx, hy, xy, xD, yD, hu, bD, pq, ?_, ?_, ?_⟩
  · rw [d₁, d₂]
    omega
  · rw [d₁, d₂, union₁, eE₁, eU₂]
    have k := Nat.mul_le_mul_left (D.card - (pooledLower a b b).card) h₁
    nlinarith
  · rw [d₁, d₂, union₁, eE₂, eU₁]
    have k := Nat.mul_le_mul_left (D.card - (pooledLower a b b).card) h₂
    nlinarith

/-- **Closed form of `CutCertificate` at a cut with a top `u ≠ b`**: a head
with at most `|D|` outside labels not above it, or two heads and weights
`p, q` satisfying the two outside inequalities with bound `|D|`. -/
theorem cutCertificate_iff_of_top {a b u : P} {D : Finset P} (ideal : BranchIdeal a b D)
    (bD : b ∈ D) (hu : u ∈ D) (top : ∀ z ∈ D, z ≤ u) (bu : b ≠ u) :
    CutCertificate a b D ↔
      (∃ x : P, Branch a b x ∧ x ∉ D ∧ (outsideGate a b x D).card ≤ D.card) ∨
      ∃ x y : P, ∃ p q : Nat, Branch a b x ∧ Branch a b y ∧ x ≠ y ∧ x ∉ D ∧ y ∉ D ∧
        0 < p + q ∧
        p * (outsideEarlier a b x y D).card + q * (outsideGate a b y D).card ≤
          (p + q) * D.card ∧
        p * (outsideGate a b x D).card + q * (outsideEarlier a b y x D).card ≤
          (p + q) * D.card := by
  constructor
  · rintro (h | h)
    · exact Or.inl ((singleCertificate_iff_of_top ideal hu top).mp h)
    · exact Or.inr (outside_of_weightedCertificate ideal h)
  · rintro (h | ⟨x, y, p, q, hx, hy, xy, xD, yD, pq, h₁, h₂⟩)
    · exact Or.inl ((singleCertificate_iff_of_top ideal hu top).mpr h)
    · exact Or.inr (weightedCertificate_of_top ideal bD hu top bu hx hy xy xD yD pq h₁ h₂)

#print axioms card_pooledUpper_eq
#print axioms outsideGate_le_of_singleCertificate
#print axioms singleCertificate_of_outsideGate_le
#print axioms singleCertificate_iff_of_top
#print axioms two_le_outsideGate_of_fork
#print axioms card_earlierGate_eq
#print axioms outside_of_weightedCertificate
#print axioms weightedCertificate_of_top
#print axioms cutCertificate_iff_of_top

end WidthThree.BlockPropagation
