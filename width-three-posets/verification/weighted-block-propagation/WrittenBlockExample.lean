import OrdinalBlocks
import IsolatedHalf

/-!
# Instance of the written block theorem: the offset-eight double-layer branch

This is the separation example of `ordinal-block-credit.md` with tail length
`9`, as a partial order on `Fin 25`:

* `0 = a` is isolated;
* `1 = b < 2 = q`, then two antichain layers `L₁ = {3, 4}` and `L₂ = {5, 6}`,
  then a tail with rails `x_k = 7 + k` and `y_k = 16 + k` (`k = 0..8`);
* the levels are ordinal: every label on a lower level is below every label on
  a higher level;
* inside the tail, `x_i < y_j` iff `j ≥ i + 8` and `y_j < x_i` iff `i ≥ j + 8`.

The rails are `X = [b, q, 3, 5, x_0, ..., x_8]` and `Y = [4, 6, y_0, ..., y_8]`.
`wholeBranch_balanced_written` applies `exists_balanced_of_written_blocks`.
The only finite computation is the written scalar condition
`A * B ≤ s * (A + B)` at the incomparable cuts (`written_table`), plus the
order axioms and the rail/level structure, all by `decide +kernel`. No cut
certificate is computed: certificates come from the symbolic theorem.
-/

namespace WidthThree.BlockPropagation.WrittenExample

open WidthThree WidthThree.WeightedLowAnchors WidthThree.BlockPropagation

/-- Block level: `a, b ↦ 0`, `q ↦ 1`, `L₁ ↦ 2`, `L₂ ↦ 3`, tail `↦ 4`. -/
def lvlN (z : Fin 25) : Nat :=
  if z.val ≤ 1 then 0 else if z.val = 2 then 1 else if z.val ≤ 4 then 2
  else if z.val ≤ 6 then 3 else 4

def onX (z : Fin 25) : Bool := decide (z.val < 16)
def tailIdx (z : Fin 25) : Nat := if z.val < 16 then z.val - 7 else z.val - 16

def ltB (u v : Fin 25) : Bool :=
  decide (u.val ≠ 0) && decide (v.val ≠ 0) &&
    (decide (lvlN u < lvlN v) ||
      (decide (lvlN u = 4) && decide (lvlN v = 4) &&
        (if onX u == onX v then decide (tailIdx u < tailIdx v)
         else decide (tailIdx u + 8 ≤ tailIdx v))))

def leB (u v : Fin 25) : Bool := decide (u = v) || ltB u v

theorem leB_refl : ∀ u : Fin 25, leB u u = true := by decide +kernel
theorem leB_trans : ∀ u v w : Fin 25, leB u v = true → leB v w = true → leB u w = true := by
  decide +kernel
theorem leB_antisymm : ∀ u v : Fin 25, leB u v = true → leB v u = true → u = v := by
  decide +kernel
theorem ltB_iff : ∀ u v : Fin 25, ltB u v = true ↔ leB u v = true ∧ ¬ leB v u = true := by
  decide +kernel

/-- The example poset. -/
def Ex : Type := Fin 25

instance : DecidableEq Ex := inferInstanceAs (DecidableEq (Fin 25))
instance : Fintype Ex := inferInstanceAs (Fintype (Fin 25))
instance (k : Nat) : OfNat Ex k := inferInstanceAs (OfNat (Fin 25) k)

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

def lvl : Ex → Nat := lvlN

/-- Left rail: `b, q`, one label of each layer, then `x_0, ..., x_8`. -/
def X : List Ex := [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15]
/-- Right rail: the other label of each layer, then `y_0, ..., y_8`. -/
def Y : List Ex := [4, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24]

/-- Computable versions of the static sets. -/
def prefixF (k : Nat) : Finset Ex := Finset.univ.filter (fun z => Branch (0 : Ex) 1 z ∧ lvl z < k)
def lowerF (u : Ex) : Finset Ex := Finset.univ.filter (fun z => Branch (0 : Ex) 1 z ∧ z ≤ u)
def gateF (x : Ex) (L : List Ex) : Finset Ex := L.toFinset.filter (fun z => ¬ x < z)

theorem prefixF_eq (k : Nat) : prefixSet (0 : Ex) 1 lvl k = prefixF k := by
  ext z
  rw [mem_prefixSet]
  simp [prefixF]

theorem lowerF_eq (u : Ex) : pooledLower (0 : Ex) 1 u = lowerF u := by
  ext z
  rw [mem_pooledLower']
  simp [lowerF]

theorem gateInc_eq (x : Ex) (L : List Ex) : gateInc x L = (gateF x L).card := by
  unfold gateInc
  congr 1
  ext z
  rw [mem_gateSet]
  simp [gateF]

/-- `WrittenBlockCondition` with computable sets. -/
def CondF (k H i j A B : Nat) : Prop :=
  (0 < i + j → A * B ≤ writtenSlack H i j * (A + B)) ∧
  (i + j = 0 → ∃ q₁ ∈ prefixF k, ∃ q₂ ∈ prefixF k,
    (∀ z ∈ prefixF k, z ≤ q₁ ∨ z ≤ q₂) ∧
    A * B ≤ (writtenGamma H (lowerF q₁).card (lowerF q₂).card - H - 1) * (A + B))

instance (k H i j A B : Nat) : Decidable (CondF k H i j A B) := by
  unfold CondF
  infer_instance

theorem cond_of_condF {k H i j A B : Nat} (h : CondF k H i j A B) :
    WrittenBlockCondition (0 : Ex) 1 lvl k H i j A B := by
  simpa only [CondF, WrittenBlockCondition, prefixF_eq, lowerF_eq] using h

def xs (I : Fin 13) : Ex := X[I.val]'I.isLt
def ys (J : Fin 11) : Ex := Y[J.val]'J.isLt

/-- The written scalar condition at every cut with incomparable heads. -/
theorem written_table : ∀ I : Fin 13, ∀ J : Fin 11, ¬ xs I ≤ ys J → ¬ ys J ≤ xs I →
    CondF (lvl (xs I)) (prefixF (lvl (xs I))).card
      (levelPart lvl (lvl (xs I)) (X.take I.val)).card
      (levelPart lvl (lvl (xs I)) (Y.take J.val)).card
      (gateF (xs I) (Y.drop J.val)).card (gateF (ys J) (X.drop I.val)).card := by
  decide +kernel

/-- `a` is isolated and `b` is minimal. -/
theorem isolated_a : ∀ z : Ex, ¬ (0 : Ex) < z ∧ ¬ z < (0 : Ex) := by decide +kernel
theorem minimal_b : ∀ z : Ex, ¬ z < (1 : Ex) := by decide +kernel

/-- **Kernel-checked instance of the written block theorem.** For `n = 25`
some branch label `z` satisfies `1/3 ≤ Pr(a < z) ≤ 2/3` over the linear
extensions of `Ex`. -/
theorem wholeBranch_balanced_written (n : Nat) :
    ∃ z, Branch (0 : Ex) 1 z ∧
      Nat.card (Ranking Ex n) ≤ 3 * jointComparisonCount (n := n) (0 : Ex) z ∧
      3 * jointComparisonCount (n := n) (0 : Ex) z ≤ 2 * Nat.card (Ranking Ex n) :=
  exists_balanced_of_written_blocks (m₁ := (15 : Ex)) (m₂ := (24 : Ex)) X Y lvl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (half_of_isolated (by decide +kernel) isolated_a minimal_b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun I J hI hJ _ _ xy yx => by
      rw [gateInc_eq, gateInc_eq, prefixF_eq]
      exact cond_of_condF (written_table ⟨I, hI⟩ ⟨J, hJ⟩ xy yx)

#print axioms written_table
#print axioms wholeBranch_balanced_written

end WidthThree.BlockPropagation.WrittenExample
