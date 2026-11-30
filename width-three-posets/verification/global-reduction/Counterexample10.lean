import GlobalReduction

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

The thirteen inequalities are exact linear-extension counts (`t = 637`) and
are **not** proved in Lean; they are computed by two independent programs
(`hypotheses.py` and the brute-force enumeration of `independent.py`), see
`counterexample10.log`.
-/

namespace WidthThree.BlockPropagation.Counterexample

open WidthThree WidthThree.WeightedLowAnchors WidthThree.BlockPropagation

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

#print axioms width
#print axioms notChain
#print axioms good_split
#print axioms no_certifiedGoodPair
#print axioms not_globalCertificateReduction_of_high

end WidthThree.BlockPropagation.Counterexample
