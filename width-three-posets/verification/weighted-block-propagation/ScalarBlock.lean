import TwoRailPropagation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The scalar block condition yields cut certificates

This module removes the per-cut `decide` from the two-rail propagation theorem.

* `cutCertificate_of_scalar` (arithmetic lift): at a branch ideal `D`, two
  distinct heads outside `D` and two anchors in `D`, the scalar condition
  `A * B ≤ s * (A + B)` together with the gate bounds
  `|earlierGate x y|, |earlierGate y x| ≤ C`, `|pooledUpper x| ≤ C + A`,
  `|pooledUpper y| ≤ C + B` and the anchor credit `C + s ≤ anchorCredit u v`
  produces a `CutCertificate`.
* Rail identification: for a two-rail cover `X, Y` of the branch and a rail
  cut `D = railCut X Y I J` that is a branch ideal, with heads `x = X[I]`,
  `y = Y[J]`:
  `earlierGate x y = insert x D` when the heads are incomparable
  (`earlierGate_eq_insert`), and
  `|pooledUpper x| = |D| + 1 + gateInc x (Y.drop J)` for disjoint rails
  (`card_pooledUpper_eq`), where `gateInc x L` counts the labels of `L` that
  are not strict successors of `x`.  In an ordinal two-rail block this count is
  the written gate increment `A = u_i - j`.
* `railCut_certificate_of_scalar`: at every proper rail cut that is a branch
  ideal containing `b`, a certificate exists provided the scalar condition
  holds whenever both heads exist and are incomparable, with `C = |D| + 1`.
  One-head, comparable-head and exhausted-rail cuts need no hypothesis.
* `exists_balanced_of_rail_scalar`: the corresponding specialisation of
  `exists_balanced_of_rail_certificates`.

No statement here proves the 1/3–2/3 conjecture: the good pair, the
`Pr(a < b) ≤ 1/2` hypothesis, the two-rail cover and the scalar condition at
incomparable cuts are all explicit hypotheses.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

/-! ## Arithmetic -/

/-- Exact two-anchor credit `min |D(u)| |D(v)| + |D(u) ∪ D(v)|`. -/
def anchorCredit (a b u v : P) : Nat :=
  min (pooledLower a b u).card (pooledLower a b v).card + unionSize a b u v

/-- The clipped weighted anchor budget follows from the unclipped one:
`2αβ ≤ (α+β) max(α,β)`. -/
theorem weighted_budget_of_max (α β U K w : Nat) (h : K + w * max α β ≤ 2 * w * U) :
    (α + β) * K + 2 * w * (α * β) ≤ 2 * w * ((α + β) * U) := by
  have key : 2 * (α * β) ≤ (α + β) * max α β := by
    rcases le_total α β with hle | hle
    · rw [max_eq_right hle]
      have := Nat.mul_le_mul_right β hle
      nlinarith
    · rw [max_eq_left hle]
      have := Nat.mul_le_mul_right α hle
      nlinarith
  calc (α + β) * K + 2 * w * (α * β) = (α + β) * K + w * (2 * (α * β)) := by ring
    _ ≤ (α + β) * K + w * ((α + β) * max α β) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left w key) _
    _ = (α + β) * (K + w * max α β) := by ring
    _ ≤ (α + β) * (2 * w * U) := Nat.mul_le_mul_left _ h
    _ = 2 * w * ((α + β) * U) := by ring

/-- The repeated-anchor budget, written with one zero deficit. -/
theorem weighted_budget_of_zero (α U K w : Nat) (h : K ≤ 2 * w * U) :
    (α + 0) * K + 2 * w * (α * 0) ≤ 2 * w * ((α + 0) * U) := by
  calc (α + 0) * K + 2 * w * (α * 0) = α * K := by ring
    _ ≤ α * (2 * w * U) := Nat.mul_le_mul_left α h
    _ = 2 * w * ((α + 0) * U) := by ring

/-! ## One cut -/

/-- **Scalar block condition at one cut.** All hypotheses are static. With
`C` an upper bound for both earlier gates, `A, B` the gate increments and
`s` the anchor slack, `A * B ≤ s * (A + B)` gives a cut certificate. The
certificate is single-headed if `A = 0` or `B = 0`; otherwise it is the
weighted certificate with head weights `(B, A)`, using the anchors `u, v`
or, if their downsets coincide, the repeated anchor `u` paired with a strictly
smaller label of `D`. -/
theorem cutCertificate_of_scalar {a b x y u v : P} {D : Finset P} {C A B s : Nat}
    (ideal : BranchIdeal a b D)
    (hx : Branch a b x) (hy : Branch a b y) (hxy : x ≠ y) (xD : x ∉ D) (yD : y ∉ D)
    (uD : u ∈ D) (vD : v ∈ D) (hC : 2 ≤ C)
    (gxy : (earlierGate a b x y).card ≤ C) (gyx : (earlierGate a b y x).card ≤ C)
    (ux : (pooledUpper a b x).card ≤ C + A) (uy : (pooledUpper a b y).card ≤ C + B)
    (credit : C + s ≤ anchorCredit a b u v) (scalar : A * B ≤ s * (A + B)) :
    CutCertificate a b D := by
  unfold anchorCredit at credit
  rcases Nat.eq_zero_or_pos A with hA | hA
  · exact Or.inl ⟨x, u, v, hx, xD, uD, vD, by omega⟩
  rcases Nat.eq_zero_or_pos B with hB | hB
  · exact Or.inl ⟨y, u, v, hy, yD, uD, vD, by omega⟩
  have sPos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      have := Nat.mul_pos hA hB
      simp at scalar
      omega
    · exact h
  have k1 : B * (earlierGate a b x y).card + A * (pooledUpper a b y).card ≤
      (B + A) * (C + s) := by
    have h1 := Nat.mul_le_mul_left B gxy
    have h2 := Nat.mul_le_mul_left A uy
    nlinarith
  have k2 : B * (pooledUpper a b x).card + A * (earlierGate a b y x).card ≤
      (B + A) * (C + s) := by
    have h1 := Nat.mul_le_mul_left B ux
    have h2 := Nat.mul_le_mul_left A gyx
    nlinarith
  have hLu := card_lower_le_union_left a b u v
  have hLv := card_lower_le_union_right a b u v
  have unionComm : unionSize a b v u = unionSize a b u v := by
    unfold unionSize
    rw [Finset.union_comm]
  by_cases pos : 0 < deficit a b u v + deficit a b v u
  · have hmax : min (pooledLower a b u).card (pooledLower a b v).card + unionSize a b u v +
        max (deficit a b u v) (deficit a b v u) = 2 * unionSize a b u v := by
      unfold deficit
      rw [unionComm]
      unfold unionSize at *
      omega
    have budget (K : Nat) (hK : K ≤ (B + A) * (C + s)) :
        (deficit a b u v + deficit a b v u) * K +
            2 * (B + A) * (deficit a b u v * deficit a b v u) ≤
          2 * (B + A) * ((deficit a b u v + deficit a b v u) * unionSize a b u v) := by
      apply weighted_budget_of_max
      have h1 := Nat.mul_le_mul_left (B + A) credit
      have h2 : (B + A) * (min (pooledLower a b u).card (pooledLower a b v).card +
            unionSize a b u v) + (B + A) * max (deficit a b u v) (deficit a b v u) =
          2 * (B + A) * unionSize a b u v := by
        rw [← mul_add, hmax]
        ring
      unfold unionSize at *
      omega
    exact Or.inr ⟨x, y, u, v, B, A, hx, hy, hxy, xD, yD, uD, vD, by omega, pos,
      budget _ k1, budget _ k2⟩
  · -- Both deficits vanish: `D(u) = D(v)`. Use `u` against a smaller label.
    have du : (pooledLower a b u).card = unionSize a b u v := by
      unfold deficit at pos
      rw [unionComm] at pos
      unfold unionSize at *
      omega
    have dv : (pooledLower a b v).card = unionSize a b u v := by
      unfold deficit at pos
      rw [unionComm] at pos
      unfold unionSize at *
      omega
    have two : 1 < (pooledLower a b u).card := by
      rw [du, dv, min_self] at credit
      omega
    obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne two u
    obtain ⟨hwB, hwle⟩ := mem_pooledLower'.mp hw
    have wD : w ∈ D := ideal.down w u hwB uD hwle
    have uIn : u ∈ pooledLower a b u := mem_pooledLower'.mpr ⟨ideal.sub u uD, le_rfl⟩
    have sub : pooledLower a b w ⊆ pooledLower a b u := by
      intro z hz
      obtain ⟨hzB, hzw⟩ := mem_pooledLower'.mp hz
      exact mem_pooledLower'.mpr ⟨hzB, hzw.trans hwle⟩
    have uNot : u ∉ pooledLower a b w := fun h =>
      hwu (le_antisymm hwle (mem_pooledLower'.mp h).2)
    have strict : (pooledLower a b w).card < (pooledLower a b u).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub, fun e => uNot (e ▸ uIn)⟩)
    have uw : unionSize a b w u = (pooledLower a b u).card := by
      unfold unionSize
      rw [Finset.union_eq_right.mpr sub]
    have dwu : 0 < deficit a b w u := by
      unfold deficit
      omega
    have duw : deficit a b u w = 0 := by
      unfold deficit
      have : unionSize a b u w = unionSize a b w u := by
        unfold unionSize
        rw [Finset.union_comm]
      omega
    have budget (K : Nat) (hK : K ≤ (B + A) * (C + s)) :
        (deficit a b w u + deficit a b u w) * K +
            2 * (B + A) * (deficit a b w u * deficit a b u w) ≤
          2 * (B + A) * ((deficit a b w u + deficit a b u w) * unionSize a b w u) := by
      rw [duw]
      apply weighted_budget_of_zero
      rw [uw]
      rw [du, dv, min_self] at credit
      have := Nat.mul_le_mul_left (B + A) credit
      rw [du]
      nlinarith
    exact Or.inr ⟨x, y, w, u, B, A, hx, hy, hxy, xD, yD, wD, uD, by omega, by omega,
      budget _ k1, budget _ k2⟩

/-! ## Rails -/

/-- Labels of `L` that are not strict successors of `x`. -/
def gateSet (x : P) (L : List P) : Finset P := by
  classical
  exact L.toFinset.filter (fun z => ¬ x < z)

/-- The gate increment of the head `x` against the remaining opposite rail `L`. -/
def gateInc (x : P) (L : List P) : Nat := (gateSet x L).card

omit [Fintype P] in
theorem mem_gateSet {x z : P} {L : List P} : z ∈ gateSet x L ↔ z ∈ L ∧ ¬ x < z := by
  classical
  simp [gateSet]

omit [Fintype P] in
/-- The gate increment is the written `u - J`: if `u ≥ J` is the first index
whose label is a strict successor of `x` (or `u = |L|` if there is none),
then exactly the labels at indices `J, ..., u - 1` are not above `x`. -/
theorem gateInc_eq_firstSucc {x : P} {L : List P} (hL : L.Pairwise (· < ·)) {J u : Nat}
    (hJu : J ≤ u) (hu : u ≤ L.length)
    (before : ∀ m (hm : m < L.length), J ≤ m → m < u → ¬ x < L[m])
    (atU : ∀ hu' : u < L.length, x < L[u]) :
    gateInc x (L.drop J) = u - J := by
  have nd : ((L.drop J).take (u - J)).Nodup :=
    (hL.nodup.sublist (List.drop_sublist J L)).sublist (List.take_sublist _ _)
  have eq : gateSet x (L.drop J) = ((L.drop J).take (u - J)).toFinset := by
    ext z
    rw [mem_gateSet, List.mem_toFinset]
    constructor
    · rintro ⟨hz, hxz⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_drop_iff_getElem.mp hz
      rcases Nat.lt_or_ge (J + m) u with h | h
      · refine List.mem_take_iff_getElem.mpr ⟨m, ?_, ?_⟩
        · simp only [List.length_drop]
          omega
        · rw [List.getElem_drop]
      · exfalso
        apply hxz
        have hu' : u < L.length := by omega
        rcases Nat.lt_or_ge u (J + m) with h' | h'
        · exact (atU hu').trans (List.pairwise_iff_getElem.mp hL u (J + m) hu' (by omega) h')
        · have e : J + m = u := by omega
          simp only [e]
          exact atU hu'
    · intro hz
      obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp hz
      simp only [List.length_drop] at hm
      refine ⟨List.getElem_mem _, ?_⟩
      rw [List.getElem_drop]
      exact before (J + m) (by omega) (by omega) (by omega)
  unfold gateInc
  rw [eq, List.toFinset_card_of_nodup nd, List.length_take, List.length_drop]
  omega

omit [PartialOrder P] [Fintype P] in
theorem mem_railCut {X Y : List P} {I J : Nat} {z : P} :
    z ∈ railCut X Y I J ↔ z ∈ X.take I ∨ z ∈ Y.take J := by
  simp [railCut]

omit [PartialOrder P] [Fintype P] in
theorem railCut_comm (X Y : List P) (I J : Nat) : railCut X Y I J = railCut Y X J I := by
  unfold railCut
  rw [Finset.union_comm]

omit [Fintype P] [DecidableEq P] in
theorem rail_cases {L : List P} (hL : L.Pairwise (· < ·)) {z : P} (hz : z ∈ L) {I : Nat}
    (hI : I < L.length) : z ∈ L.take I ∨ z = L[I] ∨ L[I] < z := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  rcases lt_trichotomy k I with h | rfl | h
  · exact Or.inl (List.mem_take_iff_getElem.mpr ⟨k, lt_min h hk, rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (List.pairwise_iff_getElem.mp hL I k hI hk h))

omit [Fintype P] [DecidableEq P] in
theorem le_last_of_mem_take {L : List P} (hL : L.Pairwise (· < ·)) {I : Nat}
    (hI : I ≤ L.length) (h0 : 0 < I) {z : P} (hz : z ∈ L.take I) :
    z ≤ L[I - 1]'(by omega) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hz
  have hk' : k < I := lt_of_lt_of_le hk (min_le_left _ _)
  rcases Nat.lt_or_ge k (I - 1) with h | h
  · exact (List.pairwise_iff_getElem.mp hL k (I - 1) (by omega) (by omega) h).le
  · have e : k = I - 1 := by omega
    subst e
    exact le_rfl

omit [PartialOrder P] [Fintype P] [DecidableEq P] in
theorem last_mem_take {L : List P} {I : Nat} (hI : I ≤ L.length) (h0 : 0 < I) :
    L[I - 1]'(by omega) ∈ L.take I :=
  List.mem_take_iff_getElem.mpr ⟨I - 1, by omega, rfl⟩

omit [Fintype P] in
theorem head_not_mem_railCut {X Y : List P} (hX : X.Pairwise (· < ·))
    (disjoint : ∀ z, z ∈ X → z ∉ Y) {I J : Nat} (hI : I < X.length) :
    X[I] ∉ railCut X Y I J := by
  rw [mem_railCut]
  rintro (h | h)
  · obtain ⟨k, hk, e⟩ := List.mem_take_iff_getElem.mp h
    have hk' : k < I := lt_of_lt_of_le hk (min_le_left _ _)
    have lt := List.pairwise_iff_getElem.mp hX k I (by omega) hI hk'
    rw [e] at lt
    exact lt_irrefl _ lt
  · exact disjoint _ (List.getElem_mem hI) (List.mem_of_mem_take h)

/-- Earlier-gate identification, upper bound: if `x = X[I]` precedes
`y = Y[J]`, only `x` and the cut can precede `x`. -/
theorem earlierGate_subset_insert {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y) {I J : Nat}
    (hI : I < X.length) (hJ : J < Y.length) :
    earlierGate a b X[I] Y[J] ⊆ insert X[I] (railCut X Y I J) := by
  intro z hz
  obtain ⟨hzB, hxz, hyz⟩ := mem_earlierGate.mp hz
  rw [Finset.mem_insert, mem_railCut]
  rcases cover z hzB with h | h
  · rcases rail_cases hX h hI with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact absurd h hxz
  · rcases rail_cases hY h hJ with h | h | h
    · exact Or.inr (Or.inr h)
    · exact absurd (le_of_eq h.symm) hyz
    · exact absurd h.le hyz

/-- Earlier-gate identification: for incomparable heads the earlier gate is
exactly the cut plus the head, so `|earlierGate x y| = |D| + 1 = C`. -/
theorem earlierGate_eq_insert {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z) {I J : Nat}
    (hI : I < X.length) (hJ : J < Y.length)
    (ideal : BranchIdeal a b (railCut X Y I J))
    (xD : X[I] ∉ railCut X Y I J) (yD : Y[J] ∉ railCut X Y I J) (yx : ¬ Y[J] ≤ X[I]) :
    earlierGate a b X[I] Y[J] = insert X[I] (railCut X Y I J) := by
  apply Finset.Subset.antisymm (earlierGate_subset_insert hX hY cover hI hJ)
  intro z hz
  rw [mem_earlierGate]
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨railsBranch _ (Or.inl (List.getElem_mem hI)), lt_irrefl _, yx⟩
  · refine ⟨ideal.sub z hz, fun h => xD ?_, fun h => yD ?_⟩
    · exact ideal.down _ z (railsBranch _ (Or.inl (List.getElem_mem hI))) hz h.le
    · exact ideal.down _ z (railsBranch _ (Or.inr (List.getElem_mem hJ))) hz h

theorem card_earlierGate_le {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y) {I J : Nat}
    (hI : I < X.length) (hJ : J < Y.length) :
    (earlierGate a b X[I] Y[J]).card ≤ (railCut X Y I J).card + 1 :=
  (Finset.card_le_card (earlierGate_subset_insert hX hY cover hI hJ)).trans
    (Finset.card_insert_le _ _)

/-- Upper-gate identification, upper bound. -/
theorem pooledUpper_subset {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y) {I J : Nat}
    (hI : I < X.length) :
    pooledUpper a b X[I] ⊆ insert X[I] (railCut X Y I J) ∪ gateSet X[I] (Y.drop J) := by
  intro z hz
  obtain ⟨hzB, hxz⟩ := mem_pooledUpper'.mp hz
  rw [Finset.mem_union, Finset.mem_insert, mem_railCut, mem_gateSet]
  rcases cover z hzB with h | h
  · rcases rail_cases hX h hI with h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl h)
    · exact absurd h hxz
  · rw [← List.take_append_drop J Y, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨h, hxz⟩

theorem card_pooledUpper_le {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y) {I J : Nat}
    (hI : I < X.length) :
    (pooledUpper a b X[I]).card ≤ (railCut X Y I J).card + 1 + gateInc X[I] (Y.drop J) := by
  have := Finset.card_le_card (pooledUpper_subset (J := J) hX cover hI)
  have := Finset.card_union_le (insert X[I] (railCut X Y I J)) (gateSet X[I] (Y.drop J))
  have := Finset.card_insert_le X[I] (railCut X Y I J)
  unfold gateInc
  omega

/-- Upper-gate identification: with disjoint rails,
`|pooledUpper x| = |D| + 1 + A` with `A = gateInc x (Y.drop J)`. -/
theorem card_pooledUpper_eq {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (disjoint : ∀ z, z ∈ X → z ∉ Y) {I J : Nat} (hI : I < X.length)
    (ideal : BranchIdeal a b (railCut X Y I J)) :
    (pooledUpper a b X[I]).card = (railCut X Y I J).card + 1 + gateInc X[I] (Y.drop J) := by
  have xD := head_not_mem_railCut (J := J) hX disjoint hI
  have eq : pooledUpper a b X[I] = insert X[I] (railCut X Y I J) ∪ gateSet X[I] (Y.drop J) := by
    apply Finset.Subset.antisymm (pooledUpper_subset hX cover hI)
    intro z hz
    rw [mem_pooledUpper']
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨railsBranch _ (Or.inl (List.getElem_mem hI)), lt_irrefl _⟩
      · exact ⟨ideal.sub z hz, fun h => xD
          (ideal.down _ z (railsBranch _ (Or.inl (List.getElem_mem hI))) hz h.le)⟩
    · obtain ⟨hz, hxz⟩ := mem_gateSet.mp hz
      exact ⟨railsBranch z (Or.inr (List.mem_of_mem_drop hz)), hxz⟩
  have disj : Disjoint (insert X[I] (railCut X Y I J)) (gateSet X[I] (Y.drop J)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have zdrop := (mem_gateSet.mp hz').1
    have zY : z ∈ Y := List.mem_of_mem_drop zdrop
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact disjoint _ (List.getElem_mem hI) zY
    · rcases mem_railCut.mp hz with h | h
      · exact disjoint z (List.mem_of_mem_take h) zY
      · have nd : Y.Nodup := hY.nodup
        rw [← List.take_append_drop J Y] at nd
        exact List.disjoint_of_nodup_append nd h zdrop
  rw [eq, Finset.card_union_of_disjoint disj, Finset.card_insert_of_notMem xD]
  rfl

/-- If `x = X[I]` precedes the opposite head (or the opposite rail is
exhausted), then only `x` and the cut can lie in its upper gate. -/
theorem pooledUpper_subset_of_first {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y) {I J : Nat}
    (hI : I < X.length) (hJ : J ≤ Y.length)
    (first : ∀ hJ' : J < Y.length, X[I] ≤ Y[J]) :
    pooledUpper a b X[I] ⊆ insert X[I] (railCut X Y I J) := by
  intro z hz
  obtain ⟨hzB, hxz⟩ := mem_pooledUpper'.mp hz
  rw [Finset.mem_insert, mem_railCut]
  rcases cover z hzB with h | h
  · rcases rail_cases hX h hI with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact absurd h hxz
  · by_cases hJ' : J < Y.length
    · rcases rail_cases hY h hJ' with h | h | h
      · exact Or.inr (Or.inr h)
      · rcases lt_or_eq_of_le (first hJ') with h' | h'
        · rw [← h] at h'
          exact absurd h' hxz
        · exact Or.inl (h.trans h'.symm)
      · rcases lt_or_eq_of_le (first hJ') with h' | h'
        · exact absurd (h'.trans h) hxz
        · rw [← h'] at h
          exact absurd h hxz
    · have e : J = Y.length := by omega
      refine Or.inr (Or.inr ?_)
      rw [e, List.take_length]
      exact h

/-- Every rail cut containing `b` has anchors with credit at least `|D| + 1`:
the last labels of the two rail prefixes (repeated if one prefix is empty). -/
theorem exists_railCut_anchors {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·)) {I J : Nat}
    (hI : I ≤ X.length) (hJ : J ≤ Y.length)
    (ideal : BranchIdeal a b (railCut X Y I J)) (bD : b ∈ railCut X Y I J) :
    ∃ u ∈ railCut X Y I J, ∃ v ∈ railCut X Y I J,
      (railCut X Y I J).card + 1 ≤ anchorCredit a b u v := by
  have credit (u v : P) (uD : u ∈ railCut X Y I J) (vD : v ∈ railCut X Y I J)
      (dom : ∀ z ∈ railCut X Y I J, z ≤ u ∨ z ≤ v) :
      (railCut X Y I J).card + 1 ≤ anchorCredit a b u v := by
    have sub : railCut X Y I J ⊆ pooledLower a b u ∪ pooledLower a b v := by
      intro z hz
      rw [Finset.mem_union, mem_pooledLower', mem_pooledLower']
      rcases dom z hz with h | h
      · exact Or.inl ⟨ideal.sub z hz, h⟩
      · exact Or.inr ⟨ideal.sub z hz, h⟩
    have hu : 0 < (pooledLower a b u).card :=
      Finset.card_pos.mpr ⟨u, mem_pooledLower'.mpr ⟨ideal.sub u uD, le_rfl⟩⟩
    have hv : 0 < (pooledLower a b v).card :=
      Finset.card_pos.mpr ⟨v, mem_pooledLower'.mpr ⟨ideal.sub v vD, le_rfl⟩⟩
    have := Finset.card_le_card sub
    unfold anchorCredit unionSize
    omega
  rcases Nat.eq_zero_or_pos I with hI0 | hI0 <;> rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · subst hI0
    subst hJ0
    simp [mem_railCut] at bD
  · have vD : Y[J - 1]'(by omega) ∈ railCut X Y I J :=
      mem_railCut.mpr (Or.inr (last_mem_take hJ hJ0))
    refine ⟨_, vD, _, vD, credit _ _ vD vD fun z hz => ?_⟩
    rcases mem_railCut.mp hz with h | h
    · subst hI0
      simp at h
    · exact Or.inl (le_last_of_mem_take hY hJ hJ0 h)
  · have uD : X[I - 1]'(by omega) ∈ railCut X Y I J :=
      mem_railCut.mpr (Or.inl (last_mem_take hI hI0))
    refine ⟨_, uD, _, uD, credit _ _ uD uD fun z hz => ?_⟩
    rcases mem_railCut.mp hz with h | h
    · exact Or.inl (le_last_of_mem_take hX hI hI0 h)
    · subst hJ0
      simp at h
  · have uD : X[I - 1]'(by omega) ∈ railCut X Y I J :=
      mem_railCut.mpr (Or.inl (last_mem_take hI hI0))
    have vD : Y[J - 1]'(by omega) ∈ railCut X Y I J :=
      mem_railCut.mpr (Or.inr (last_mem_take hJ hJ0))
    refine ⟨_, uD, _, vD, credit _ _ uD vD fun z hz => ?_⟩
    rcases mem_railCut.mp hz with h | h
    · exact Or.inl (le_last_of_mem_take hX hI hI0 h)
    · exact Or.inr (le_last_of_mem_take hY hJ hJ0 h)

/-- A single-head certificate whenever some head has upper gate inside
`insert head D`. -/
theorem single_of_upper_subset {a b h : P} {D : Finset P}
    (hh : Branch a b h) (hD : h ∉ D) (sub : pooledUpper a b h ⊆ insert h D)
    (anchors : ∃ u ∈ D, ∃ v ∈ D, D.card + 1 ≤ anchorCredit a b u v) :
    SingleCertificate a b D := by
  obtain ⟨u, uD, v, vD, cr⟩ := anchors
  refine ⟨h, u, v, hh, hD, uD, vD, ?_⟩
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le h D)
  unfold anchorCredit at cr
  omega

/-- **Rail cut certificate from the scalar condition.** For a two-rail cover
by disjoint increasing rails, every proper rail cut that is a branch ideal
containing `b` has a cut certificate, provided that whenever both heads
`x = X[I]`, `y = Y[J]` exist and are incomparable there are anchors `u, v` in
the cut and a slack `s` with `|D| + 1 + s ≤ anchorCredit u v` and
`A * B ≤ s * (A + B)`, where `A = gateInc x (Y.drop J)` and
`B = gateInc y (X.drop I)`. -/
theorem railCut_certificate_of_scalar {a b : P} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (disjoint : ∀ z, z ∈ X → z ∉ Y) {I J : Nat}
    (hI : I ≤ X.length) (hJ : J ≤ Y.length)
    (ideal : BranchIdeal a b (railCut X Y I J)) (bD : b ∈ railCut X Y I J)
    (proper : ∃ z, Branch a b z ∧ z ∉ railCut X Y I J)
    (scalar : ∀ (hI' : I < X.length) (hJ' : J < Y.length), ¬ X[I] ≤ Y[J] → ¬ Y[J] ≤ X[I] →
      ∃ u ∈ railCut X Y I J, ∃ v ∈ railCut X Y I J, ∃ s : Nat,
        (railCut X Y I J).card + 1 + s ≤ anchorCredit a b u v ∧
        gateInc X[I] (Y.drop J) * gateInc Y[J] (X.drop I) ≤
          s * (gateInc X[I] (Y.drop J) + gateInc Y[J] (X.drop I))) :
    CutCertificate a b (railCut X Y I J) := by
  have anchors := exists_railCut_anchors (a := a) hX hY hI hJ ideal bD
  have disjoint' : ∀ z, z ∈ Y → z ∉ X := fun z hY hX => disjoint z hX hY
  have cover' : ∀ z, Branch a b z → z ∈ Y ∨ z ∈ X := fun z hz => (cover z hz).symm
  have hb : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z := railsBranch
  have xHead (hI' : I < X.length) (first : ∀ hJ' : J < Y.length, X[I] ≤ Y[J]) :
      CutCertificate a b (railCut X Y I J) :=
    Or.inl (single_of_upper_subset (hb _ (Or.inl (List.getElem_mem hI')))
      (head_not_mem_railCut hX disjoint hI')
      (pooledUpper_subset_of_first hX hY cover hI' hJ first) anchors)
  have yHead (hJ' : J < Y.length) (first : ∀ hI' : I < X.length, Y[J] ≤ X[I]) :
      CutCertificate a b (railCut X Y I J) := by
    have sub := pooledUpper_subset_of_first (a := a) hY hX cover' hJ' hI first
    rw [← railCut_comm] at sub
    have yD := head_not_mem_railCut (J := I) hY disjoint' hJ'
    rw [← railCut_comm] at yD
    exact Or.inl (single_of_upper_subset (hb _ (Or.inr (List.getElem_mem hJ'))) yD sub
      anchors)
  by_cases hI' : I < X.length
  · by_cases hJ' : J < Y.length
    · by_cases xy : X[I] ≤ Y[J]
      · exact xHead hI' fun _ => xy
      by_cases yx : Y[J] ≤ X[I]
      · exact yHead hJ' fun _ => yx
      obtain ⟨u, uD, v, vD, s, cr, sc⟩ := scalar hI' hJ' xy yx
      have xD := head_not_mem_railCut (J := J) hX disjoint hI'
      have yD := head_not_mem_railCut (J := I) hY disjoint' hJ'
      rw [← railCut_comm] at yD
      have gyx := card_earlierGate_le (a := a) hY hX cover' hJ' hI'
      rw [← railCut_comm] at gyx
      have uy := card_pooledUpper_le (a := a) (J := I) hY cover' hJ'
      rw [← railCut_comm] at uy
      have hC : 2 ≤ (railCut X Y I J).card + 1 :=
        Nat.succ_le_succ (Finset.card_pos.mpr ⟨b, bD⟩)
      exact cutCertificate_of_scalar ideal (hb _ (Or.inl (List.getElem_mem hI')))
        (hb _ (Or.inr (List.getElem_mem hJ'))) (fun e => xy (le_of_eq e)) xD yD uD vD hC
        (card_earlierGate_le hX hY cover hI' hJ') gyx
        (card_pooledUpper_le hX cover hI') uy cr sc
    · exact xHead hI' fun h => absurd h hJ'
  · by_cases hJ' : J < Y.length
    · exact yHead hJ' fun h => absurd h hI'
    · exfalso
      obtain ⟨z, hz, out⟩ := proper
      apply out
      rw [mem_railCut, show I = X.length by omega, show J = Y.length by omega,
        List.take_length, List.take_length]
      exact cover z hz

/-- **Balanced label from the scalar condition on a two-rail branch.**
Specialisation of `exists_balanced_of_rail_certificates`: every certificate is
produced symbolically by `railCut_certificate_of_scalar`, so the only
cut-dependent hypothesis is the scalar condition at rail cuts whose two heads
exist and are incomparable. -/
theorem exists_balanced_of_rail_scalar {a b m₁ m₂ : P} (X Y : List P)
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (half : 2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n))
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (disjoint : ∀ z, z ∈ X → z ∉ Y)
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (scalar : ∀ I J (hI : I < X.length) (hJ : J < Y.length),
      BranchIdeal a b (railCut X Y I J) → b ∈ railCut X Y I J →
      ¬ X[I] ≤ Y[J] → ¬ Y[J] ≤ X[I] →
      ∃ u ∈ railCut X Y I J, ∃ v ∈ railCut X Y I J, ∃ s : Nat,
        (railCut X Y I J).card + 1 + s ≤ anchorCredit a b u v ∧
        gateInc X[I] (Y.drop J) * gateInc Y[J] (X.drop I) ≤
          s * (gateInc X[I] (Y.drop J) + gateInc Y[J] (X.drop I))) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) :=
  exists_balanced_of_rail_certificates X Y hba hab hd half hX hY cover railsBranch hm₁ hm₂
    maxima fun I hI J hJ ideal bD proper =>
      railCut_certificate_of_scalar hX hY cover railsBranch disjoint hI hJ ideal bD proper
        fun hI' hJ' => scalar I J hI' hJ' ideal bD

#print axioms weighted_budget_of_max
#print axioms cutCertificate_of_scalar
#print axioms earlierGate_eq_insert
#print axioms card_pooledUpper_eq
#print axioms gateInc_eq_firstSucc
#print axioms exists_railCut_anchors
#print axioms railCut_certificate_of_scalar
#print axioms exists_balanced_of_rail_scalar

end
end WidthThree.BlockPropagation
