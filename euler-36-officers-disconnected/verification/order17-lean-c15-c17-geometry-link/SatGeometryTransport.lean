import C14GeometryDeps06

namespace LatinGap.PairEncoding.SatGeometryTransport

/-- Each witness for an ordered geometry row is also a witness for the raw
SAT row if every signed literal of the former is present in the latter. -/
theorem holdsRaw {v : Nat → Bool} {ordered raw : List Int}
    (h : NumberedHolds v ordered)
    (covered : ordered.all (fun lit => raw.contains lit) = true) :
    NumberedHolds v raw := by
  obtain ⟨l, hl, hn, hv⟩ := h
  exact ⟨l, List.contains_iff_mem.mp (List.all_eq_true.mp covered l hl), hn, hv⟩

theorem satOrderedLeaf {codes : List Nat} {v : Nat → Bool} {row : List Int}
    (modeled : ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c)
    (mem : row ∈ archiveAllUsedCNF codes) :
    (dimacsSatValuation v).satisfies_fmla (Sat.Fmla.one (asSatNumberedClause row)) :=
  ⟨fun _ hc => by
    rw [List.mem_singleton.mp hc]
    exact numberedHolds_sat_forward v row (modeled row mem)⟩

theorem satRawLeaf {codes : List Nat} {v : Nat → Bool} {ordered raw : List Int}
    (modeled : ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c)
    (mem : ordered ∈ archiveAllUsedCNF codes)
    (covered : ordered.all (fun lit => raw.contains lit) = true) :
    (dimacsSatValuation v).satisfies_fmla (Sat.Fmla.one (asSatNumberedClause raw)) :=
  ⟨fun _ hc => by
    rw [List.mem_singleton.mp hc]
    exact numberedHolds_sat_forward v raw (holdsRaw (modeled ordered mem) covered)⟩

theorem satAnd {v : Sat.Valuation} {a b : Sat.Fmla}
    (left : v.satisfies_fmla a) (right : v.satisfies_fmla b) :
    v.satisfies_fmla (Sat.Fmla.and a b) :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (left.1 c) (right.1 c)⟩

#print axioms holdsRaw
#print axioms satOrderedLeaf
#print axioms satRawLeaf
#print axioms satAnd

end LatinGap.PairEncoding.SatGeometryTransport
