import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Lean.Elab.Tactic.Omega

namespace FranklOverlapCount
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Each common representative gives a distinct proper output, in
addition to the distinguished output from the two maxima. -/
theorem representative_overlap_bound
    {leaves R S : Finset α} {outcomes : Finset β} {top : β}
    (hR : R ⊆ leaves) (hS : S ⊆ leaves)
    (htop : top ∈ outcomes) (joinAt : α → β)
    (hinto : ∀ a ∈ R ∩ S, joinAt a ∈ outcomes.erase top)
    (hinj : ∀ a ∈ R ∩ S, ∀ b ∈ R ∩ S, joinAt a = joinAt b → a = b) :
    R.card + S.card + 1 ≤ leaves.card + outcomes.card := by
  have hunion : (R ∪ S).card ≤ leaves.card :=
    Finset.card_le_card (Finset.union_subset hR hS)
  have hinter : (R ∩ S).card ≤ (outcomes.erase top).card :=
    Finset.card_le_card_of_injOn joinAt hinto hinj
  have hsum := Finset.card_union_add_card_inter R S
  have htopcard := Finset.card_erase_add_one htop
  omega

/-- A common representative is omitted by both corresponding sets.
Because each left omission group is disjoint from all the other left
omission groups, it distinguishes its join from every other such join. -/
theorem disjoint_omission_representative_bound
    {leaves R S U V : Finset α} {outcomes : Finset (Finset α)}
    (hR : R ⊆ leaves) (hS : S ⊆ leaves)
    (htop : U ∪ V ∈ outcomes) (left right : α → Finset α)
    (hleftTop : ∀ a ∈ R, a ∈ U)
    (hleftOmit : ∀ a ∈ R, a ∉ left a)
    (hrightOmit : ∀ a ∈ S, a ∉ right a)
    (hother : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a ∈ left b)
    (hjoins : ∀ a ∈ R ∩ S, left a ∪ right a ∈ outcomes) :
    R.card + S.card + 1 ≤ leaves.card + outcomes.card := by
  apply representative_overlap_bound hR hS htop (fun a => left a ∪ right a)
  · intro a ha
    obtain ⟨haR, haS⟩ := Finset.mem_inter.mp ha
    refine Finset.mem_erase.mpr ⟨?_, hjoins a ha⟩
    intro h
    have hm : a ∈ left a ∪ right a :=
      h.symm ▸ Finset.mem_union.mpr (Or.inl (hleftTop a haR))
    exact (Finset.mem_union.mp hm).elim (hleftOmit a haR) (hrightOmit a haS)
  · intro a ha b hb h
    by_contra hab
    obtain ⟨haR, haS⟩ := Finset.mem_inter.mp ha
    have hbR := (Finset.mem_inter.mp hb).1
    have hm : a ∈ left a ∪ right a :=
      h.symm ▸ Finset.mem_union.mpr (Or.inl (hother a haR b hbR hab))
    exact (Finset.mem_union.mp hm).elim (hleftOmit a haR) (hrightOmit a haS)

/-- The overlap and frequency inequalities of the 29-trace profile
cannot hold together. The combinatorial facts supplying these
inequalities are separate hypotheses here. -/
theorem frequency_overlap_contradiction
    (L a1 a2 a3 e1 e2 e3 z1 z2 z3 : ℕ)
    (hLow : z1 + z2 + z3 = a1 + a2 + a3 + 1)
    (hHigh : a2 + e2 + z2 + 3 * (a3 + e3 + z3) + 9 ≤ a1 + e1 + z1)
    (hA1 : a1 ≤ 3) (hE3 : 2 ≤ e3) (hZ2 : 3 ≤ z2) (hZ3 : L + 1 ≤ z3)
    (hOverlap : 2 * e1 ≤ e2 + 6 * L + 6) : False := by
  omega

#print axioms representative_overlap_bound
#print axioms disjoint_omission_representative_bound
#print axioms frequency_overlap_contradiction
end FranklOverlapCount
