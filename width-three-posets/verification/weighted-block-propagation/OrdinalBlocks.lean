import ScalarBlock

/-!
# The written ordinal-block condition, symbolically

An ordinal sequence of two-rail blocks is described by two increasing,
disjoint rails `X, Y` covering the branch and a level function `lvl` (the
block index) such that labels on lower levels lie strictly below labels on
higher levels (`ordinal`). The label `b` is alone on the lowest level
(`bottom`); an initial chain is a sequence of one-label levels.

At a rail cut whose heads `x = X[I]`, `y = Y[J]` are incomparable, both heads
lie on the same level `k = lvl x`. The written quantities are

* `H = |prefixSet k|`, the number of branch labels on lower levels;
* `i, j`, the numbers of labels of level `k` in `X.take I` and `Y.take J`;
* `A = gateInc x (Y.drop J)`, `B = gateInc y (X.drop I)` (the gate increments,
  with `|pooledUpper x| = |D| + 1 + A` by `card_pooledUpper_eq`);
* `s = H - 1 + max (min i j) |i - j|` if `i + j > 0`, and
  `s = Γ - H - 1` with `Γ = max (H + min d₁ d₂) (2 max d₁ d₂)` for two labels
  `q₁, q₂` dominating the preceding prefix if `i = j = 0`.

`exists_balanced_of_written_blocks` proves that `A * B ≤ s * (A + B)` at every
such cut, together with the good-pair hypotheses, gives a balanced label.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

/-- Branch labels on levels below `k`: the preceding ordinal prefix. -/
def prefixSet (a b : P) (lvl : P → Nat) (k : Nat) : Finset P := by
  classical
  exact Finset.univ.filter (fun z => Branch a b z ∧ lvl z < k)

/-- Labels of `L` on level `k`. -/
def levelPart (lvl : P → Nat) (k : Nat) (L : List P) : Finset P :=
  L.toFinset.filter (fun z => lvl z = k)

/-- The written slack for `i + j > 0`. -/
def writtenSlack (H i j : Nat) : Nat := H - 1 + max (min i j) (i - j + (j - i))

/-- The written zero-index credit `Γ`. -/
def writtenGamma (H d₁ d₂ : Nat) : Nat := max (H + min d₁ d₂) (2 * max d₁ d₂)

/-- The written scalar block condition at one cut, with all quantities as
parameters. -/
def WrittenBlockCondition (a b : P) (lvl : P → Nat) (k H i j A B : Nat) : Prop :=
  (0 < i + j → A * B ≤ writtenSlack H i j * (A + B)) ∧
  (i + j = 0 → ∃ q₁ ∈ prefixSet a b lvl k, ∃ q₂ ∈ prefixSet a b lvl k,
    (∀ z ∈ prefixSet a b lvl k, z ≤ q₁ ∨ z ≤ q₂) ∧
    A * B ≤ (writtenGamma H (pooledLower a b q₁).card (pooledLower a b q₂).card - H - 1) *
      (A + B))

omit [DecidableEq P] in
theorem mem_prefixSet {a b z : P} {lvl : P → Nat} {k : Nat} :
    z ∈ prefixSet a b lvl k ↔ Branch a b z ∧ lvl z < k := by
  classical
  simp [prefixSet]

omit [PartialOrder P] [Fintype P] in
theorem mem_levelPart {lvl : P → Nat} {k : Nat} {L : List P} {z : P} :
    z ∈ levelPart lvl k L ↔ z ∈ L ∧ lvl z = k := by
  simp [levelPart]

omit [Fintype P] [DecidableEq P] in
theorem lt_of_mem_take {L : List P} (hL : L.Pairwise (· < ·)) {I : Nat} (hI : I < L.length)
    {z : P} (hz : z ∈ L.take I) : z < L[I] := by
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hz
  exact List.pairwise_iff_getElem.mp hL k I (by omega) hI (lt_of_lt_of_le hk (min_le_left _ _))

omit [PartialOrder P] [Fintype P] in
theorem pos_of_levelPart {lvl : P → Nat} {k : Nat} {L : List P} {I : Nat}
    (pos : 0 < (levelPart lvl k (L.take I)).card) : 0 < I := by
  rcases Nat.eq_zero_or_pos I with h | h
  · subst h
    simp [levelPart] at pos
  · exact h

theorem anchorCredit_self (a b u : P) :
    anchorCredit a b u u = 2 * (pooledLower a b u).card := by
  unfold anchorCredit unionSize
  rw [Finset.union_self, min_self]
  ring

theorem anchorCredit_ge_of_cover {a b u v : P} {D : Finset P}
    (sub : D ⊆ pooledLower a b u ∪ pooledLower a b v) :
    min (pooledLower a b u).card (pooledLower a b v).card + D.card ≤ anchorCredit a b u v := by
  unfold anchorCredit unionSize
  have := Finset.card_le_card sub
  omega

/-- The last labelled anchor of a rail prefix that meets level `k` sees the
whole preceding prefix and the level-`k` part of its own rail prefix. -/
theorem levelAnchor_bound {a b : P} {lvl : P → Nat} {k : Nat} {L : List P}
    (hL : L.Pairwise (· < ·)) (hLB : ∀ z ∈ L, Branch a b z)
    (ordinal : ∀ z w, Branch a b z → Branch a b w → lvl z < lvl w → z < w)
    {I : Nat} (hI : I ≤ L.length) (h0 : 0 < I)
    (top : lvl (L[I - 1]'(by omega)) ≤ k)
    (pos : 0 < (levelPart lvl k (L.take I)).card) :
    (prefixSet a b lvl k).card + (levelPart lvl k (L.take I)).card ≤
      (pooledLower a b (L[I - 1]'(by omega))).card := by
  have uL : L[I - 1]'(by omega) ∈ L.take I := last_mem_take hI h0
  have uB : Branch a b (L[I - 1]'(by omega)) := hLB _ (List.mem_of_mem_take uL)
  have lvlu : lvl (L[I - 1]'(by omega)) = k := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp pos
    obtain ⟨hzL, hzk⟩ := mem_levelPart.mp hz
    have hzu : z ≤ L[I - 1]'(by omega) := le_last_of_mem_take hL hI h0 hzL
    by_contra ne
    have lt : lvl (L[I - 1]'(by omega)) < lvl z := by omega
    exact not_le_of_gt (ordinal _ _ uB (hLB z (List.mem_of_mem_take hzL)) lt) hzu
  have disj : Disjoint (prefixSet a b lvl k) (levelPart lvl k (L.take I)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have := (mem_prefixSet.mp h1).2
    have := (mem_levelPart.mp h2).2
    omega
  rw [← Finset.card_union_of_disjoint disj]
  apply Finset.card_le_card
  intro z hz
  rw [mem_pooledLower']
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hzB, hzk⟩ := mem_prefixSet.mp hz
    exact ⟨hzB, (ordinal _ _ hzB uB (by omega)).le⟩
  · obtain ⟨hzL, _⟩ := mem_levelPart.mp hz
    exact ⟨hLB z (List.mem_of_mem_take hzL), le_last_of_mem_take hL hI h0 hzL⟩

/-- **The written condition implies the rail scalar condition** at a cut with
incomparable heads. -/
theorem scalar_of_written {a b : P} {lvl : P → Nat} {X Y : List P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (disjoint : ∀ z, z ∈ X → z ∉ Y)
    (ordinal : ∀ z w, Branch a b z → Branch a b w → lvl z < lvl w → z < w)
    (bottom : ∀ z, Branch a b z → z ≠ b → lvl b < lvl z)
    {I J : Nat} (hI : I < X.length) (hJ : J < Y.length)
    (ideal : BranchIdeal a b (railCut X Y I J)) (bD : b ∈ railCut X Y I J)
    (xy : ¬ X[I] ≤ Y[J]) (yx : ¬ Y[J] ≤ X[I])
    (written : WrittenBlockCondition a b lvl (lvl X[I]) (prefixSet a b lvl (lvl X[I])).card
      (levelPart lvl (lvl X[I]) (X.take I)).card (levelPart lvl (lvl X[I]) (Y.take J)).card
      (gateInc X[I] (Y.drop J)) (gateInc Y[J] (X.drop I))) :
    ∃ u ∈ railCut X Y I J, ∃ v ∈ railCut X Y I J, ∃ s : Nat,
      (railCut X Y I J).card + 1 + s ≤ anchorCredit a b u v ∧
      gateInc X[I] (Y.drop J) * gateInc Y[J] (X.drop I) ≤
        s * (gateInc X[I] (Y.drop J) + gateInc Y[J] (X.drop I)) := by
  obtain ⟨wPos, wZero⟩ := written
  have hXB : ∀ z ∈ X, Branch a b z := fun z hz => railsBranch z (Or.inl hz)
  have hYB : ∀ z ∈ Y, Branch a b z := fun z hz => railsBranch z (Or.inr hz)
  have hxB : Branch a b X[I] := hXB _ (List.getElem_mem hI)
  have hyB : Branch a b Y[J] := hYB _ (List.getElem_mem hJ)
  have xD := head_not_mem_railCut (J := J) hX disjoint hI
  have lvlY : lvl Y[J] = lvl X[I] := by
    rcases lt_trichotomy (lvl Y[J]) (lvl X[I]) with h | h | h
    · exact absurd (ordinal _ _ hyB hxB h).le yx
    · exact h
    · exact absurd (ordinal _ _ hxB hyB h).le xy
  have lvlD : ∀ z ∈ railCut X Y I J, lvl z ≤ lvl X[I] := by
    intro z hz
    by_contra h
    rcases mem_railCut.mp hz with h' | h'
    · exact lt_asymm (lt_of_mem_take hX hI h') (ordinal _ _ hxB (ideal.sub z hz) (by omega))
    · exact lt_asymm (lt_of_mem_take hY hJ h') (ordinal _ _ hyB (ideal.sub z hz) (by omega))
  have preD : prefixSet a b lvl (lvl X[I]) ⊆ railCut X Y I J := by
    intro z hz
    obtain ⟨hzB, hzk⟩ := mem_prefixSet.mp hz
    have zx : z < X[I] := ordinal _ _ hzB hxB hzk
    have zy : z < Y[J] := ordinal _ _ hzB hyB (by omega)
    rw [mem_railCut]
    rcases cover z hzB with h | h
    · rcases rail_cases hX h hI with h | h | h
      · exact Or.inl h
      · exact absurd (lt_of_eq_of_lt h.symm zx) (lt_irrefl _)
      · exact absurd (h.trans zx) (lt_irrefl _)
    · rcases rail_cases hY h hJ with h | h | h
      · exact Or.inr h
      · exact absurd (lt_of_eq_of_lt h.symm zy) (lt_irrefl _)
      · exact absurd (h.trans zy) (lt_irrefl _)
  have cardD : (railCut X Y I J).card ≤ (prefixSet a b lvl (lvl X[I])).card +
      (levelPart lvl (lvl X[I]) (X.take I)).card +
      (levelPart lvl (lvl X[I]) (Y.take J)).card := by
    have sub : railCut X Y I J ⊆ prefixSet a b lvl (lvl X[I]) ∪
        levelPart lvl (lvl X[I]) (X.take I) ∪ levelPart lvl (lvl X[I]) (Y.take J) := by
      intro z hz
      rw [Finset.mem_union, Finset.mem_union, mem_prefixSet, mem_levelPart, mem_levelPart]
      have := lvlD z hz
      by_cases hlt : lvl z < lvl X[I]
      · exact Or.inl (Or.inl ⟨ideal.sub z hz, hlt⟩)
      · rcases mem_railCut.mp hz with h | h
        · exact Or.inl (Or.inr ⟨h, by omega⟩)
        · exact Or.inr ⟨h, by omega⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have Hpos : 0 < (prefixSet a b lvl (lvl X[I])).card :=
    Finset.card_pos.mpr ⟨b, mem_prefixSet.mpr ⟨ideal.sub b bD,
      bottom _ hxB fun e => xD (by rw [e]; exact bD)⟩⟩
  by_cases zero : (levelPart lvl (lvl X[I]) (X.take I)).card +
      (levelPart lvl (lvl X[I]) (Y.take J)).card = 0
  · -- `i = j = 0`: the preceding prefix and its two dominating labels.
    obtain ⟨q₁, h₁, q₂, h₂, dom, sc⟩ := wZero zero
    have pD (q : P) (hq : q ∈ prefixSet a b lvl (lvl X[I])) : 0 < (pooledLower a b q).card :=
      Finset.card_pos.mpr ⟨q, mem_pooledLower'.mpr ⟨(mem_prefixSet.mp hq).1, le_rfl⟩⟩
    have p₁ := pD q₁ h₁
    have p₂ := pD q₂ h₂
    by_cases pair : 2 * max (pooledLower a b q₁).card (pooledLower a b q₂).card ≤
        (prefixSet a b lvl (lvl X[I])).card +
          min (pooledLower a b q₁).card (pooledLower a b q₂).card
    · have sub : prefixSet a b lvl (lvl X[I]) ⊆ pooledLower a b q₁ ∪ pooledLower a b q₂ := by
        intro z hz
        rw [Finset.mem_union, mem_pooledLower', mem_pooledLower']
        rcases dom z hz with h | h
        · exact Or.inl ⟨(mem_prefixSet.mp hz).1, h⟩
        · exact Or.inr ⟨(mem_prefixSet.mp hz).1, h⟩
      have cr := anchorCredit_ge_of_cover sub
      refine ⟨q₁, preD h₁, q₂, preD h₂, _, ?_, sc⟩
      unfold writtenGamma
      omega
    · by_cases le : (pooledLower a b q₂).card ≤ (pooledLower a b q₁).card
      · refine ⟨q₁, preD h₁, q₁, preD h₁, _, ?_, sc⟩
        rw [anchorCredit_self]
        unfold writtenGamma
        omega
      · refine ⟨q₂, preD h₂, q₂, preD h₂, _, ?_, sc⟩
        rw [anchorCredit_self]
        unfold writtenGamma
        omega
  · have sc := wPos (by omega)
    -- anchors at the ends of the two rail prefixes
    have uBound (hi : 0 < (levelPart lvl (lvl X[I]) (X.take I)).card) :
        ∃ h0 : 0 < I, X[I - 1]'(by omega) ∈ railCut X Y I J ∧
          (prefixSet a b lvl (lvl X[I])).card + (levelPart lvl (lvl X[I]) (X.take I)).card ≤
            (pooledLower a b (X[I - 1]'(by omega))).card := by
      have h0 := pos_of_levelPart hi
      have uD : X[I - 1]'(by omega) ∈ railCut X Y I J :=
        mem_railCut.mpr (Or.inl (last_mem_take hI.le h0))
      exact ⟨h0, uD, levelAnchor_bound hX hXB ordinal hI.le h0 (lvlD _ uD) hi⟩
    have vBound (hj : 0 < (levelPart lvl (lvl X[I]) (Y.take J)).card) :
        ∃ h0 : 0 < J, Y[J - 1]'(by omega) ∈ railCut X Y I J ∧
          (prefixSet a b lvl (lvl X[I])).card + (levelPart lvl (lvl X[I]) (Y.take J)).card ≤
            (pooledLower a b (Y[J - 1]'(by omega))).card := by
      have h0 := pos_of_levelPart hj
      have vD : Y[J - 1]'(by omega) ∈ railCut X Y I J :=
        mem_railCut.mpr (Or.inr (last_mem_take hJ.le h0))
      exact ⟨h0, vD, levelAnchor_bound hY hYB ordinal hJ.le h0 (lvlD _ vD) hj⟩
    by_cases pair : 0 < (levelPart lvl (lvl X[I]) (X.take I)).card ∧
        0 < (levelPart lvl (lvl X[I]) (Y.take J)).card ∧
        (levelPart lvl (lvl X[I]) (X.take I)).card - (levelPart lvl (lvl X[I]) (Y.take J)).card +
          ((levelPart lvl (lvl X[I]) (Y.take J)).card -
            (levelPart lvl (lvl X[I]) (X.take I)).card) ≤
          min (levelPart lvl (lvl X[I]) (X.take I)).card
            (levelPart lvl (lvl X[I]) (Y.take J)).card
    · obtain ⟨hi, hj, _⟩ := pair
      obtain ⟨hI0, uD, du⟩ := uBound hi
      obtain ⟨hJ0, vD, dv⟩ := vBound hj
      have sub : railCut X Y I J ⊆ pooledLower a b (X[I - 1]'(by omega)) ∪
          pooledLower a b (Y[J - 1]'(by omega)) := by
        intro z hz
        rw [Finset.mem_union, mem_pooledLower', mem_pooledLower']
        rcases mem_railCut.mp hz with h | h
        · exact Or.inl ⟨ideal.sub z hz, le_last_of_mem_take hX hI.le hI0 h⟩
        · exact Or.inr ⟨ideal.sub z hz, le_last_of_mem_take hY hJ.le hJ0 h⟩
      have cr := anchorCredit_ge_of_cover sub
      refine ⟨_, uD, _, vD, _, ?_, sc⟩
      unfold writtenSlack
      omega
    · by_cases le : (levelPart lvl (lvl X[I]) (Y.take J)).card ≤
          (levelPart lvl (lvl X[I]) (X.take I)).card
      · have hi : 0 < (levelPart lvl (lvl X[I]) (X.take I)).card :=
          Nat.pos_of_ne_zero fun h => zero (by rw [h] at le; rw [h, Nat.le_zero.mp le])
        obtain ⟨_, uD, du⟩ := uBound hi
        refine ⟨_, uD, _, uD, _, ?_, sc⟩
        rw [anchorCredit_self]
        unfold writtenSlack
        omega
      · obtain ⟨_, vD, dv⟩ := vBound (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le le))
        refine ⟨_, vD, _, vD, _, ?_, sc⟩
        rw [anchorCredit_self]
        unfold writtenSlack
        omega

/-- **Balanced label from the written ordinal-block condition.** All
hypotheses are explicit: the good pair (`hba`, `hab`, `hd`, `half`), the
two-rail cover by disjoint increasing rails, the ordinal levels with `b`
alone at the bottom, two dominating branch labels, and the written scalar
condition `A * B ≤ s * (A + B)` at every rail cut that is a branch ideal
containing `b` and whose two heads exist and are incomparable. -/
theorem exists_balanced_of_written_blocks {a b m₁ m₂ : P} (X Y : List P) (lvl : P → Nat)
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (half : 2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n))
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (disjoint : ∀ z, z ∈ X → z ∉ Y)
    (ordinal : ∀ z w, Branch a b z → Branch a b w → lvl z < lvl w → z < w)
    (bottom : ∀ z, Branch a b z → z ≠ b → lvl b < lvl z)
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (written : ∀ I J (hI : I < X.length) (hJ : J < Y.length),
      BranchIdeal a b (railCut X Y I J) → b ∈ railCut X Y I J →
      ¬ X[I] ≤ Y[J] → ¬ Y[J] ≤ X[I] →
      WrittenBlockCondition a b lvl (lvl X[I]) (prefixSet a b lvl (lvl X[I])).card
        (levelPart lvl (lvl X[I]) (X.take I)).card (levelPart lvl (lvl X[I]) (Y.take J)).card
        (gateInc X[I] (Y.drop J)) (gateInc Y[J] (X.drop I))) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) :=
  exists_balanced_of_rail_scalar X Y hba hab hd half hX hY cover railsBranch disjoint hm₁ hm₂
    maxima fun I J hI hJ ideal bD xy yx =>
      scalar_of_written hX hY cover railsBranch disjoint ordinal bottom hI hJ ideal bD xy yx
        (written I J hI hJ ideal bD xy yx)

#print axioms levelAnchor_bound
#print axioms scalar_of_written
#print axioms exists_balanced_of_written_blocks

end
end WidthThree.BlockPropagation
