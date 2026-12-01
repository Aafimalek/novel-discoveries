import CutPropagation

/-!
# Two-rail branches: finitely many cuts

Suppose the exclusive branch is covered by two strictly increasing lists `X`
and `Y` (two rails). This covers every ordinal sequence of two-rail blocks:
concatenate the initial chain and the left rails of successive blocks into `X`
and the right rails into `Y`; the ordinal sum makes both concatenations
strictly increasing. Arbitrary cross relations inside a block are allowed.

Every branch ideal is then the union of a prefix of `X` and a prefix of `Y`,
so the certificate hypothesis of `exists_balanced_of_cut_certificates` needs
to be checked only at the `(|X| + 1) * (|Y| + 1)` prefix pairs.
-/

namespace WidthThree.BlockPropagation

open WidthThree WidthThree.WeightedLowAnchors

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {n : Nat}

omit [Fintype P] [DecidableEq P] in
/-- Along a strictly increasing list, a predicate closed downward along the
list selects a prefix. -/
theorem filter_eq_take_of_down (Q : P → Prop) [DecidablePred Q] :
    ∀ L : List P, L.Pairwise (· < ·) →
      (∀ u v, u ∈ L → v ∈ L → u < v → Q v → Q u) →
      L.filter (fun z => Q z) = L.take (L.filter (fun z => Q z)).length
  | [], _, _ => rfl
  | h :: t, hL, down => by
    rw [List.pairwise_cons] at hL
    by_cases hh : Q h
    · have ih := filter_eq_take_of_down Q t hL.2
        (fun u v hu hv huv hq => down u v (List.mem_cons_of_mem _ hu)
          (List.mem_cons_of_mem _ hv) huv hq)
      simp only [List.filter_cons, hh, decide_true, ite_true, List.length_cons,
        List.take_succ_cons]
      exact congrArg (h :: ·) ih
    · have none : t.filter (fun z => Q z) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv hq
        exact hh (down h v List.mem_cons_self (List.mem_cons_of_mem _ hv)
          (hL.1 v hv) (of_decide_eq_true hq))
      simp only [List.filter_cons, hh, decide_false, none]
      rfl

/-- The cut given by a prefix of each rail. -/
def railCut (X Y : List P) (i j : Nat) : Finset P :=
  (X.take i).toFinset ∪ (Y.take j).toFinset

omit [Fintype P] in
/-- A branch ideal inside a two-rail cover is a rail cut. -/
theorem branchIdeal_eq_railCut {a b : P} {X Y : List P} {D : Finset P}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (ideal : BranchIdeal a b D) (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z) :
    ∃ i ≤ X.length, ∃ j ≤ Y.length, D = railCut X Y i j := by
  have down (L : List P) (hL : ∀ z ∈ L, Branch a b z) :
      ∀ u v, u ∈ L → v ∈ L → u < v → v ∈ D → u ∈ D :=
    fun u v hu _ huv hv => ideal.down u v (hL u hu) hv huv.le
  have takeX := filter_eq_take_of_down (· ∈ D) X hX
    (down X fun z hz => railsBranch z (Or.inl hz))
  have takeY := filter_eq_take_of_down (· ∈ D) Y hY
    (down Y fun z hz => railsBranch z (Or.inr hz))
  refine ⟨(X.filter (· ∈ D)).length, List.length_filter_le _ _,
    (Y.filter (· ∈ D)).length, List.length_filter_le _ _, ?_⟩
  unfold railCut
  rw [← takeX, ← takeY]
  ext z
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hz
    rcases cover z (ideal.sub z hz) with h | h
    · exact Or.inl ⟨h, hz⟩
    · exact Or.inr ⟨h, hz⟩
  · rintro (h | h)
    · exact h.2
    · exact h.2

/-- **Two-rail block propagation.** For a branch covered by two strictly
increasing rails (in particular, any ordinal sequence of two-rail blocks after
an initial chain), certificates at the finitely many proper rail cuts that are
branch ideals containing `b` imply that some branch label is balanced with
`a`. -/
theorem exists_balanced_of_rail_certificates {a b m₁ m₂ : P} (X Y : List P)
    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (half : 2 * jointComparisonCount (n := n) a b ≤ Nat.card (Ranking P n))
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·))
    (cover : ∀ z, Branch a b z → z ∈ X ∨ z ∈ Y)
    (railsBranch : ∀ z, z ∈ X ∨ z ∈ Y → Branch a b z)
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (certificates : ∀ i ≤ X.length, ∀ j ≤ Y.length,
      BranchIdeal a b (railCut X Y i j) → b ∈ railCut X Y i j →
      (∃ z, Branch a b z ∧ z ∉ railCut X Y i j) → CutCertificate a b (railCut X Y i j)) :
    ∃ z, Branch a b z ∧
      Nat.card (Ranking P n) ≤ 3 * jointComparisonCount (n := n) a z ∧
      3 * jointComparisonCount (n := n) a z ≤ 2 * Nat.card (Ranking P n) := by
  refine exists_balanced_of_cut_certificates hba hab hd half hm₁ hm₂ maxima ?_
  intro D ideal bD proper
  obtain ⟨i, hi, j, hj, rfl⟩ := branchIdeal_eq_railCut hX hY cover ideal railsBranch
  exact certificates i hi j hj ideal bD proper

#print axioms filter_eq_take_of_down
#print axioms branchIdeal_eq_railCut
#print axioms exists_balanced_of_rail_certificates

end
end WidthThree.BlockPropagation
