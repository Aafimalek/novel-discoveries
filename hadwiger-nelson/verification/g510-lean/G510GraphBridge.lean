import G510RawBase

namespace HN.G510
open HN.ColourCNF

/-- Relabelling sending `a, b, c` to `0, 1, 2`. -/
def relabel (a b c x : Fin 4) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

theorem relabel_inj : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
    ∀ x y : Fin 4, relabel a b c x = relabel a b c y → x = y := by
  decide

theorem no_four_colouring_of_coreUnsat
    (bridge : RawBridge.expected.subsumes core.cnf) (h : core.cnf.proof Sat.Clause.nil) : ¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2 := by
  rintro ⟨colour, hc⟩
  obtain ⟨t1, t2, t3⟩ := triangle
  have hab := hc _ t1
  have hbc := hc _ t2
  have hac := hc _ t3
  simp only at hab hbc hac
  set a := colour 0
  set b := colour 3
  set c := colour 4
  let col : Fin 510 → Fin 4 := fun i => relabel a b c (colour i)
  let colN : Nat → Nat := fun u => if h : u < 510 then (col ⟨u, h⟩).val else 0
  have hN : ∀ i : Fin 510, colN i.val = (col i).val := fun i => by simp [colN, i.isLt]
  have hcol : ∀ u, colN u < 4 := fun u => by
    by_cases h : u < 510 <;> simp [colN, h]
  have hE : ∀ e ∈ edgesNat, colN e.1 ≠ colN e.2 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    simp only [hN]
    intro heq
    exact hc e' he' (relabel_inj a b c hab hbc hac _ _ (Fin.ext heq))
  have hF : ∀ f ∈ fixedCols, colN f.1 = f.2 := by
    intro f hf
    simp only [fixedCols, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hN 0).trans (by simp [col, relabel])
    · exact (hN 3).trans (by simp [col, relabel, Ne.symm hab])
    · exact (hN 4).trans (by simp [col, relabel, Ne.symm hac, Ne.symm hbc])
  have modeled := colourFmla_sat 510 4 edgesNat fixedCols colN hcol hE hF
  exact h _ ⟨fun c hc => modeled.1 c (bridge.1 c hc)⟩

#print axioms no_four_colouring_of_coreUnsat

end HN.G510
