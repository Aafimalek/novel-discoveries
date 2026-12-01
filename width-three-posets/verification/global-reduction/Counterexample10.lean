import GlobalReduction
import LinearExtensionCount

/-!
# A ten-element width-three poset with no certified good pair

The poset `Ex` on `Fin 10` has strict downsets (as bitmasks, bit `i` of the
`j`-th mask set iff `i < j`)

    [0, 0, 2, 2, 10, 14, 11, 27, 91, 255].

It is one of the nine ten-element width-three posets for which the exhaustive
census (`census3.py`, `independent.py`) finds no `CertifiedGoodPair`.

Kernel-checked here, by `decide +kernel` and the theorems of
`GlobalReduction.lean`:

* `Ex` is a partial order of width at most three (three covering chains) and
  is not a chain;
* `good_split`: every good pair `(a, b)` either has a fork directly above `b`,
  or is one of the thirteen pairs in `nofork`;
* `no_certifiedGoodPair`: hence, **if** each of the thirteen pairs in
  `nofork` has `Pr(a < b) > 2/3`, no pair is a `CertifiedGoodPair` (the first
  kind fails `no_bottom_fork_of_certifiedGoodPair`, the second fails
  `3 c(b) ≤ 2 t`);
* `not_globalCertificateReduction_of_high`: under the same thirteen
  inequalities, `GlobalCertificateReduction` is false.

The thirteen inequalities are now proved in the kernel as well, with the
verified enumerator of `LinearExtensionCount.lean`:

* `exts_length`, `t_eq`: `Ex` has exactly `637` linear extensions;
* `high_counts`, `high`: each pair of `nofork` has `2 t < 3 c(a, b)`;
* `not_globalCertificateReduction`: **`GlobalCertificateReduction` is false**
  (no hypothesis);
* `hasBalancedPair`: `Pr(0 < 3) = 321/637`, so `Ex` itself satisfies the
  1/3–2/3 property; it refutes the reduction, not the conjecture.
-/

namespace WidthThree.BlockPropagation.Counterexample

open WidthThree WidthThree.WeightedLowAnchors WidthThree.BlockPropagation
  WidthThree.LinearExtensionCount

/-- Strict downsets as bitmasks. -/
def downMask (j : Fin 10) : Nat := [0, 0, 2, 2, 10, 14, 11, 27, 91, 255].getD j.val 0

def ltB (u v : Fin 10) : Bool := (downMask v).testBit u.val

def leB (u v : Fin 10) : Bool := decide (u = v) || ltB u v

theorem leB_refl : ∀ u : Fin 10, leB u u = true := by decide +kernel
theorem leB_trans : ∀ u v w : Fin 10, leB u v = true → leB v w = true → leB u w = true := by
  decide +kernel
theorem leB_antisymm : ∀ u v : Fin 10, leB u v = true → leB v u = true → u = v := by
  decide +kernel
theorem ltB_iff : ∀ u v : Fin 10, ltB u v = true ↔ leB u v = true ∧ ¬ leB v u = true := by
  decide +kernel

/-- The example poset. -/
def Ex : Type := Fin 10

instance : DecidableEq Ex := inferInstanceAs (DecidableEq (Fin 10))
instance : Fintype Ex := inferInstanceAs (Fintype (Fin 10))
instance (k : Nat) : OfNat Ex k := inferInstanceAs (OfNat (Fin 10) k)

instance : PartialOrder Ex where
  le u v := leB u v = true
  lt u v := ltB u v = true
  le_refl := leB_refl
  le_trans := leB_trans
  le_antisymm := leB_antisymm
  lt_iff_le_not_ge := ltB_iff

instance : DecidableRel (α := Ex) (· ≤ ·) := fun u v => inferInstanceAs (Decidable (leB u v = true))
instance : DecidableRel (α := Ex) (· < ·) := fun u v => inferInstanceAs (Decidable (ltB u v = true))
instance (a b : Ex) : DecidablePred (Branch a b) := fun z =>
  inferInstanceAs (Decidable (b ≤ z ∧ ¬ a < z))

/-- Chain cover: `1 < 3 < 4 < 7 < 9`, `0 < 6 < 8`, `2 < 5`. -/
def chainIdx (z : Ex) : Fin 3 := [1, 0, 2, 0, 0, 2, 1, 0, 1, 0].getD (Fin.val (z : Fin 10)) 0

theorem chainIdx_comparable : ∀ u v : Ex, chainIdx u = chainIdx v → u ≤ v ∨ v ≤ u := by
  decide +kernel

theorem width : WidthAtMostThree Ex := by
  intro s anti
  have card := Finset.card_le_card_of_injOn (fun z : Ex => chainIdx z)
    (t := (Finset.univ : Finset (Fin 3))) (by intro z _; exact Finset.mem_univ _) (by
      intro u hu v hv huv
      by_contra ne
      rcases chainIdx_comparable u v huv with h | h
      · exact anti hu hv ne h
      · exact anti hv hu (Ne.symm ne) h)
  simpa using card

theorem notChain : NotChain Ex := ⟨(0 : Ex), (1 : Ex), by decide, by decide⟩

/-- The good pairs with no fork directly above `b`. -/
def nofork : List (Fin 10 × Fin 10) :=
  [(0, 2), (0, 4), (0, 5), (1, 0), (2, 6), (2, 7), (2, 8), (3, 2), (4, 5), (4, 6), (6, 7),
    (7, 8), (8, 9)]

/-- A pair of labels as a pair of `Fin 10` indices. -/
def key (a b : Ex) : Fin 10 × Fin 10 := (a, b)

/-- **Static split.** Every good pair either lies in `nofork` or has two
distinct minimal labels in `branch \ {b}`. -/
theorem good_split : ∀ a b : Ex, ¬ b ≤ a → ¬ a < b → (∀ z, z < a → z < b) →
    nofork.contains (key a b) = true ∨
      ∃ x y : Ex, Branch a b x ∧ Branch a b y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y ∧
        (∀ z, Branch a b z → z ≠ b → ¬ z < x) ∧ (∀ z, Branch a b z → z ≠ b → ¬ z < y) := by
  decide +kernel

/-- **No certified good pair**, assuming the thirteen pairs of `nofork` are
high (`2 t < 3 c`). -/
theorem no_certifiedGoodPair
    (high : ∀ a b : Ex, nofork.contains (key a b) = true →
      2 * Nat.card (Ranking Ex (Fintype.card Ex)) <
        3 * jointComparisonCount (n := Fintype.card Ex) a b) :
    ∀ a b : Ex, ¬ CertifiedGoodPair Ex a b := by
  intro a b h
  rcases good_split a b h.1 h.2.1 h.2.2.1 with mem | ⟨x, y, hx, hy, xb, yb, xy, xmin, ymin⟩
  · have := high a b mem
    have := h.2.2.2.1
    omega
  · exact xy (no_bottom_fork_of_certifiedGoodPair h hx hy xb yb xmin ymin)

/-- Under the same thirteen inequalities, the global certificate reduction is
false. -/
theorem not_globalCertificateReduction_of_high
    (high : ∀ a b : Ex, nofork.contains (key a b) = true →
      2 * Nat.card (Ranking Ex (Fintype.card Ex)) <
        3 * jointComparisonCount (n := Fintype.card Ex) a b) :
    ¬ GlobalCertificateReduction := by
  intro hg
  obtain ⟨a, b, hab⟩ := hg Ex width notChain
  exact no_certifiedGoodPair high a b hab

/-! ## Exact counts, kernel-checked -/

/-- The labels of `Ex` in order. -/
def univ : List Ex := List.finRange 10

theorem card_ex : Fintype.card Ex = 10 := Fintype.card_fin 10
theorem univ_len : univ.length = 10 := List.length_finRange
theorem univ_nodup : univ.Nodup := List.nodup_finRange 10
theorem univ_all : ∀ x : Ex, x ∈ univ := List.mem_finRange

/-- Number of listed linear extensions with `a` before `b`. -/
def cnt (a b : Ex) : Nat := ((exts 10 univ).filter fun l => decide (l.idxOf a < l.idxOf b)).length

theorem exts_length : (exts 10 univ).length = 637 := by decide +kernel

/-- `t = 637`. -/
theorem t_eq : Nat.card (Ranking Ex (Fintype.card Ex)) = 637 := by
  rw [card_ex, natCard_ranking univ card_ex univ_len univ_nodup univ_all, exts_length]

theorem jcc_eq (a b : Ex) : jointComparisonCount (n := Fintype.card Ex) a b = cnt a b := by
  rw [card_ex, jointComparisonCount_eq univ card_ex univ_len univ_nodup univ_all]
  rfl

/-- The comparison counts in the same order as the pairs in `nofork`. -/
theorem listed_counts :
    nofork.map (fun pair => cnt pair.1 pair.2) =
      [431, 516, 596, 495, 483, 566, 605, 453, 514, 441, 466, 466, 441] := by
  decide +kernel

theorem high_counts : ∀ a b : Ex, nofork.contains (key a b) = true → 2 * 637 < 3 * cnt a b := by
  decide +kernel

/-- The thirteen pairs of `nofork` have `Pr(a < b) > 2/3` (kernel-checked counts). -/
theorem high : ∀ a b : Ex, nofork.contains (key a b) = true →
    2 * Nat.card (Ranking Ex (Fintype.card Ex)) <
      3 * jointComparisonCount (n := Fintype.card Ex) a b := by
  intro a b h
  rw [t_eq, jcc_eq]
  exact high_counts a b h

/-- **`GlobalCertificateReduction` is false.** -/
theorem not_globalCertificateReduction : ¬ GlobalCertificateReduction :=
  not_globalCertificateReduction_of_high high

theorem cnt_0_3 : cnt 0 3 = 321 := by decide +kernel

/-- `Pr(0 < 3) = 321/637 ∈ [1/3, 2/3]`: `Ex` has a balanced pair. -/
theorem hasBalancedPair : HasBalancedPair Ex := by
  refine ⟨0, 3, by decide, by decide, ?_, ?_⟩
  · rw [t_eq, jcc_eq, cnt_0_3]
    omega
  · rw [t_eq, jcc_eq, cnt_0_3]
    omega

#print axioms width
#print axioms notChain
#print axioms good_split
#print axioms no_certifiedGoodPair
#print axioms not_globalCertificateReduction_of_high
#print axioms exts_length
#print axioms t_eq
#print axioms listed_counts
#print axioms jcc_eq
#print axioms high_counts
#print axioms high
#print axioms not_globalCertificateReduction
#print axioms hasBalancedPair

end WidthThree.BlockPropagation.Counterexample
