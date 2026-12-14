import Order17CensusSearch

namespace DegreeFiveOClique.Census

/-- One row in the numbered SAT ledger. Vertex and bit indices within
the neighborhood are zero-based, as in the archive. -/
structure CaseRow where
  edges : List (Fin 4 × Fin 4)
  masks : List Nat
  degrees : Fin 4 → ℤ

abbrev Relabel := Fin 4 → Fin 4

def relabelMask (p : Relabel) (m : Nat) : Nat :=
  (List.finRange 4).foldl (fun acc i =>
    if m.testBit i.val then acc + 2^(p i).val else acc) 0

def rowCode (s : Nat) (row : CaseRow) (p : Relabel) : List Nat :=
  ((axes s).map fun (_, x) => match x with
    | .arc i j => if (p i,p j) ∈ row.edges then 1 else 0
    | .mask m => row.masks.count (relabelMask p m.val)) ++
  List.ofFn (fun i : Fin 4 => row.masks.count (2^(p i).val))

def permittedRelabel (s : Nat) (p : Relabel) : Bool :=
  decide (∀ i j, p i = p j → i = j) &&
    decide (∀ i, (p i).val < s ↔ i.val < s)

def rowDegrees (row : CaseRow) (p : Relabel) := List.ofFn (row.degrees ∘ p)

end DegreeFiveOClique.Census
