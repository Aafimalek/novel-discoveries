import Order17NumberedCases

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

/-- Only addresses that resolve to genuine table entries and side-preserving
permutations with the requested degrees can contribute a code. -/
def allowedCodes (s : Nat) (ds : List ℤ) : List (List Nat) :=
  (candidates s ds).filterMap fun (idx,k) => do
    let row ← (table s)[idx]?
    let p ← (maps s)[k]?
    guard (permittedRelabel s p && rowDegrees row p == ds)
    return rowCode s row p

def arithmeticBudget (s : Nat) (ds : List ℤ) : Bool :=
  decide (12 ≤ ds.sum ∧ ds.sum ≤ 18 - ((s : ℤ) - 2)^2 -
    2 * (ds.countP (fun d => decide (d = 1 ∨ d = 4)) : ℤ))

def checkedCoverage (s : Nat) (D : Fin 4 → ℤ) : Bool :=
  let ds := List.ofFn D
  if arithmeticBudget s ds then
    let allowed := allowedCodes s ds
    (censusSearch s D).all (fun code => allowed.contains code)
  else true

/-- An accepted code comes with its index in the unexpanded table and
a checked bijection of the two neighbor blocks. -/
theorem allowed_address {s ds code} (hc : code ∈ allowedCodes s ds) :
    ∃ (idx k : Nat) (row : CaseRow) (p : Relabel),
      (table s)[idx]? = some row ∧ (maps s)[k]? = some p ∧
      permittedRelabel s p = true ∧ rowDegrees row p = ds ∧ rowCode s row p = code := by
  obtain ⟨⟨idx,k⟩,_,he⟩ := List.mem_filterMap.mp hc
  cases hr : (table s)[idx]? with
  | none => simp [hr] at he
  | some row =>
    cases hp : (maps s)[k]? with
    | none => simp [hr,hp] at he
    | some p =>
      by_cases hg : permittedRelabel s p = true ∧ rowDegrees row p = ds
      · exact ⟨idx,k,row,p,hr,hp,hg.1,hg.2,by simpa [hr,hp,hg.1,hg.2] using he⟩
      · simp [hr,hp,guard,hg] at he
        cases he

def degreeVector (a b c d : Fin 4) : Fin 4 → ℤ :=
  ![(a.val : ℤ) + 1, (b.val : ℤ) + 1, (c.val : ℤ) + 1, (d.val : ℤ) + 1]

end DegreeFiveOClique.Census
