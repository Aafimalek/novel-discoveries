import EulerMinTwoCaseSplit
import EulerPairEncoding

/-!
# Bridge from the label-level case split to `PairKey` statements

The archived SAT-link modules (`order17-lean-overlaps`) phrase the overlap
invariants over `LatinGap.PairEncoding.PairKey 6` with

    UnusedLow D p := ¬ Used D (p.i,p.a) (p.j,p.b) ∧ freq D (p.i,p.a) = 2 ∧ freq D (p.j,p.b) = 2
    Overlap D p k a := Used D (p.i,p.a) (k,a) ∧ Used D (p.j,p.b) (k,a)
    NoTwoOnOneSide D := ∀ p k a b, UnusedLow D p → a ≠ b → Overlap D p k a → ¬ Overlap D p k b
    NoTwoSides D := ∀ p k l a b, UnusedLow D p → k ≠ l → Overlap D p k a → ¬ Overlap D p l b
    NoOverlap D := ∀ p k a, UnusedLow D p → ¬ Overlap D p k a

Those definitions live in modules with heavy imports, so this file states
the same bodies literally (unfolded).  A downstream module that imports
both can close the gap by `exact` (definitional unfolding).
-/

namespace LatinGap.Structure17
open Finset
open LatinGap.PairEncoding

variable {n : ℕ} {D : Design n}

theorem UnusedLowPair.symm {x y : Label n} (h : UnusedLowPair D x y) :
    UnusedLowPair D y x :=
  ⟨Ne.symm h.1, h.2.2.1, h.2.1, fun hu => h.2.2.2 (used_symm hu)⟩

theorem CommonNbr.symm {x y : Label n} {k : Coord} {a : Fin n}
    (h : CommonNbr D x y k a) : CommonNbr D y x k a := ⟨h.2, h.1⟩

/-- Every pair of labels in different groups is the pair of a `PairKey`,
in one of the two orders. -/
theorem exists_pairKey {x y : Label n} (h : x.1 ≠ y.1) :
    ∃ p : PairKey n, ((p.i, p.a) = x ∧ (p.j, p.b) = y) ∨
      ((p.i, p.a) = y ∧ (p.j, p.b) = x) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨⟨x.1, y.1, hlt, x.2, y.2⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨y.1, x.1, hgt, y.2, x.2⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The label-level unused low pair of a `PairKey` is the archived
`UnusedLow` body. -/
theorem unusedLowPair_pairKey (p : PairKey n) :
    UnusedLowPair D (p.i, p.a) (p.j, p.b) ↔
      (¬ Used D (p.i, p.a) (p.j, p.b) ∧ freq D (p.i, p.a) = 2 ∧ freq D (p.j, p.b) = 2) :=
  ⟨fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩,
   fun h => ⟨ne_of_lt p.increasing, h.2.1, h.2.2, h.1⟩⟩

/-- An unused low pair, oriented as a `PairKey`. -/
theorem unusedLowPair_iff_exists_pairKey {x y : Label n} (h : UnusedLowPair D x y) :
    ∃ p : PairKey n, UnusedLowPair D (p.i, p.a) (p.j, p.b) ∧
      ((p.i, p.a) = x ∧ (p.j, p.b) = y ∨ (p.i, p.a) = y ∧ (p.j, p.b) = x) := by
  obtain ⟨p, hp⟩ := exists_pairKey h.1
  refine ⟨p, ?_, hp⟩
  rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact h
  · rw [e1, e2]; exact h.symm

/-- `¬ TwoCommonInOneGroup` is the archived `NoTwoOnOneSide` body. -/
theorem not_twoCommonInOneGroup_iff :
    ¬ TwoCommonInOneGroup D ↔
      ∀ (p : PairKey n) (k : Coord) (a b : Fin n),
        (¬ Used D (p.i, p.a) (p.j, p.b) ∧ freq D (p.i, p.a) = 2 ∧ freq D (p.j, p.b) = 2) →
        a ≠ b → (Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)) →
        ¬ (Used D (p.i, p.a) (k, b) ∧ Used D (p.j, p.b) (k, b)) := by
  constructor
  · intro h p k a b hp hab ha hb
    exact h ⟨_, _, k, a, b, (unusedLowPair_pairKey p).2 hp, hab, ha, hb⟩
  · rintro h ⟨x, y, k, a, b, hxy, hab, ha, hb⟩
    obtain ⟨p, hp, hor⟩ := unusedLowPair_iff_exists_pairKey hxy
    rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2] at ha hb
      exact h p k a b ((unusedLowPair_pairKey p).1 hp) hab ha hb
    · rw [← e1, ← e2] at ha hb
      exact h p k a b ((unusedLowPair_pairKey p).1 hp) hab ha.symm hb.symm

/-- `¬ CommonInTwoGroups` is the archived `NoTwoSides` body. -/
theorem not_commonInTwoGroups_iff :
    ¬ CommonInTwoGroups D ↔
      ∀ (p : PairKey n) (k l : Coord) (a b : Fin n),
        (¬ Used D (p.i, p.a) (p.j, p.b) ∧ freq D (p.i, p.a) = 2 ∧ freq D (p.j, p.b) = 2) →
        k ≠ l → (Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)) →
        ¬ (Used D (p.i, p.a) (l, b) ∧ Used D (p.j, p.b) (l, b)) := by
  constructor
  · intro h p k l a b hp hkl ha hb
    exact h ⟨_, _, k, l, a, b, (unusedLowPair_pairKey p).2 hp, hkl, ha, hb⟩
  · rintro h ⟨x, y, k, l, a, b, hxy, hkl, ha, hb⟩
    obtain ⟨p, hp, hor⟩ := unusedLowPair_iff_exists_pairKey hxy
    rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2] at ha hb
      exact h p k l a b ((unusedLowPair_pairKey p).1 hp) hkl ha hb
    · rw [← e1, ← e2] at ha hb
      exact h p k l a b ((unusedLowPair_pairKey p).1 hp) hkl ha.symm hb.symm

/-- "No unused low pair has a common neighbour" is the archived `NoOverlap`
body. -/
theorem no_common_iff :
    (∀ x y : Label n, UnusedLowPair D x y → ∀ g c, ¬ CommonNbr D x y g c) ↔
      ∀ (p : PairKey n) (k : Coord) (a : Fin n),
        (¬ Used D (p.i, p.a) (p.j, p.b) ∧ freq D (p.i, p.a) = 2 ∧ freq D (p.j, p.b) = 2) →
        ¬ (Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)) := by
  constructor
  · intro h p k a hp ha
    exact h _ _ ((unusedLowPair_pairKey p).2 hp) k a ha
  · intro h x y hxy g c hc
    obtain ⟨p, hp, hor⟩ := unusedLowPair_iff_exists_pairKey hxy
    rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2] at hc
      exact h p g c ((unusedLowPair_pairKey p).1 hp) hc
    · rw [← e1, ← e2] at hc
      exact h p g c ((unusedLowPair_pairKey p).1 hp) hc.symm

end LatinGap.Structure17

open LatinGap.Structure17 in
#print axioms not_twoCommonInOneGroup_iff
open LatinGap.Structure17 in
#print axioms not_commonInTwoGroups_iff
open LatinGap.Structure17 in
#print axioms no_common_iff
