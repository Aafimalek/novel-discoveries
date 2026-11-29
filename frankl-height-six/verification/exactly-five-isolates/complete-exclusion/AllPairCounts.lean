import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

namespace FranklFiveAllPair

/-- The four membership cells for two anchors. Two weak half bounds
imply that the neither-containing cell is at least the both-containing
cell. -/
theorem both_containing_le_both_avoiding
    (neither onlyP onlyQ both : Nat)
    (hp : 2 * (onlyP + both) ≤ neither + onlyP + onlyQ + both)
    (hq : 2 * (onlyQ + both) ≤ neither + onlyP + onlyQ + both) :
    both ≤ neither := by omega

/-- Representatives preferentially chosen from source coordinates.
At most m-a coordinates are unchosen. -/
theorem pure_isolate_representative_card
    (m a h chosenIsolates unchosenIsolates : Nat)
    (hSplit : h = chosenIsolates + unchosenIsolates)
    (hBudget : a + unchosenIsolates ≤ m) :
    h + a ≤ m + chosenIsolates := by omega

/-- There are at least k-3 exterior pairs, and at least one for k>=4.
These numeric bounds take the first bootstrap into the strong band. -/
theorem initial_bootstrap
    (k B used : Nat) (hk : 4 ≤ k) (hB : k-3 ≤ B)
    (hUse : 3*B ≤ used) :
    3*k < used + (2*(k+3)-3) := by omega

/-- The final count either contradicts slack at once or forces
the four-source boundary. -/
theorem second_bootstrap
    (k B used : Nat) (hk : 4 ≤ k)
    (hB : 5 ≤ k → 3 ≤ B)
    (hUse : 4*B + 3*(k-2) ≤ used)
    (hSlack : used ≤ 3*k) : k = 4 := by
  by_cases h : k = 4
  · exact h
  · have hb := hB (by omega)
    omega

theorem four_source_last_count (used : Nat) (h : 5 + 2*5 ≤ used)
    (hSlack : used ≤ 3*4) : False := by omega

/-- With one representative per atom and source coordinates chosen
preferentially, intersection with the isolates counts the pure atoms. -/
theorem representative_finset_lower_bound {α : Type*} [DecidableEq α]
    {V R I : Finset α} (hRV : R ⊆ V) (hIV : I ⊆ V) :
    R.card + I.card ≤ V.card + (R ∩ I).card := by
  have hu : (R ∪ I).card ≤ V.card := Finset.card_le_card (Finset.union_subset hRV hIV)
  have he := Finset.card_union_add_card_inter R I
  omega

/-- The final dense rank-two calculation at k=4 with six isolates:
twenty-seven nonatoms share a universe with only twenty-eight pairs.
A nonatom consuming at least three distinct pairs is impossible. -/
theorem six_isolate_dense_no_large_omission (others pairs : Nat)
    (hCount : 27 ≤ others + 1) (hPairs : others + 3 ≤ pairs)
    (hCap : pairs ≤ 28) : False := by omega

#print axioms representative_finset_lower_bound
#print axioms six_isolate_dense_no_large_omission
#print axioms both_containing_le_both_avoiding
#print axioms pure_isolate_representative_card
#print axioms initial_bootstrap
#print axioms second_bootstrap
#print axioms four_source_last_count
end FranklFiveAllPair
