import Order17CensusAddress
import Order17CensusCompleteness
import Order17Coverage1
import Order17Coverage2

namespace DegreeFiveOClique.Census

theorem numbered_cases_size : table1.size = 58 ∧ table2.size = 195 := by decide +kernel

/-- Every hypothetical order-17 graph of maximum degree five admits an
anchor and a side-preserving permutation whose full census is a numbered
row of the certificate ledger. -/
theorem order17_numbered_case {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (s : Nat) (B : Fin 17 → Fin 17 → Bool) (idx : Nat) (p : Relabel) (row : CaseRow),
      (s = 1 ∨ s = 2) ∧ Oclique B ∧
      (∀ v, v ≠ 0 → outD B v + inD B v = 5) ∧
      (∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ s)) ∧
      (∀ x, B x 0 = decide (s < x.val ∧ x.val ≤ 4)) ∧
      Monotone (fun i => 6 * maskCode B s (outsideLabel i) + (outD B (outsideLabel i)).toNat) ∧
      RealizesTable s (internalArc B) (maskMultiplicity B s) (continuationDegree B s) idx p row := by
  obtain ⟨s,B,hs,hB,hdeg,hp,hq,horder⟩ := order17_sortedPinnedCases A h hn hd
  have numeric := pinned_feasibleCensus B hB hs hp hq hdeg
  obtain ⟨idx,p,row,hrow⟩ := address_of_checks numeric (feasible_mem_search hs numeric) (by
    rcases hs with rfl | rfl
    · exact coverageSide1
    · exact coverageSide2)
  exact ⟨s,B,idx,p,row,hs,hB,hdeg,hp,hq,horder,hrow⟩

#print axioms order17_numbered_case

end DegreeFiveOClique.Census
