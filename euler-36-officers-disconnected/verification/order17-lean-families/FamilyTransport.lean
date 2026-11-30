import FamilyCNF

/-!
Transport from a modeled numbered clause list `M` to Mathlib `Sat.Fmla` leaves.
A raw solver row is satisfied when it contains every signed literal of a
member of `M` (`satRawLeaf`), or is itself a member (`satLeaf`).
-/

namespace LatinGap.PairEncoding.Families.Transport
open LatinGap LatinGap.PairEncoding

theorem satLeaf {M : List (List ℤ)} {v : ℕ → Bool} {row : List ℤ}
    (modeled : ∀ c ∈ M, NumberedHolds v c) (mem : row ∈ M) :
    (dimacsSatValuation v).satisfies_fmla (Sat.Fmla.one (asSatNumberedClause row)) :=
  ⟨fun _ hc => by
    rw [List.mem_singleton.mp hc]
    exact numberedHolds_sat_forward v row (modeled row mem)⟩

theorem satRawLeaf {M : List (List ℤ)} {v : ℕ → Bool} {ordered raw : List ℤ}
    (modeled : ∀ c ∈ M, NumberedHolds v c) (mem : ordered ∈ M)
    (covered : ordered.all (fun lit => raw.contains lit) = true) :
    (dimacsSatValuation v).satisfies_fmla (Sat.Fmla.one (asSatNumberedClause raw)) := by
  refine ⟨fun _ hc => ?_⟩
  rw [List.mem_singleton.mp hc]
  obtain ⟨l, hl, hn, hv⟩ := modeled ordered mem
  exact numberedHolds_sat_forward v raw
    ⟨l, List.contains_iff_mem.mp (List.all_eq_true.mp covered l hl), hn, hv⟩

theorem satAnd {v : Sat.Valuation} {a b : Sat.Fmla}
    (left : v.satisfies_fmla a) (right : v.satisfies_fmla b) :
    v.satisfies_fmla (Sat.Fmla.and a b) :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (left.1 c) (right.1 c)⟩

#print axioms satLeaf
#print axioms satRawLeaf
#print axioms satAnd

end LatinGap.PairEncoding.Families.Transport
