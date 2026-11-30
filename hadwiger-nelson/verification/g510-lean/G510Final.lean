import G510Edges
import RadicalTower
import ColourCNF
import G510KernelTerminal

/-!
# The plane needs five colours: a fully kernel-checked finite witness

Witness: Heule's 510-vertex unit-distance graph (CNP-SAT repository), with
exact coordinates in Q(√3, √5, √11).

* `edges_unit` (G510Edges): every one of the 2,504 listed pairs is at exact
  Euclidean distance one (tower arithmetic evaluated by the kernel).
* `coreUnsat` (G510KernelTerminal): the kernel-replayed RUP refutation of the
  DIMACS formula `core.cnf` (41,633 learned clauses, 2,302,997 hints).
* `core_eq`: that formula is literally `colourFmla 510 4 edgesNat fixedCols`.
* `no_four_colouring`: colour symmetry reduces any proper 4-colouring to one
  with the triangle 0,3,4 coloured 0,1,2, which would satisfy the formula.
-/

namespace HN.G510
open PlaneColouring HN.ColourCNF

deriving instance DecidableEq for Sat.Literal
instance : DecidableEq Sat.Clause := inferInstanceAs (DecidableEq (List Sat.Literal))

def edgesNat : List (Nat × Nat) := edges.map (fun e => (e.1.val, e.2.val))
def fixedCols : List (Nat × Nat) := [(0, 0), (3, 1), (4, 2)]

theorem core_eq : HN.G510.core.cnf = colourFmla 510 4 edgesNat fixedCols := by
  decide +kernel

/-- Relabelling sending `a, b, c` to `0, 1, 2`. -/
def relabel (a b c x : Fin 4) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

theorem relabel_inj : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
    ∀ x y : Fin 4, relabel a b c x = relabel a b c y → x = y := by
  decide

theorem triangle : ((0 : Fin 510), (3 : Fin 510)) ∈ edges ∧ ((3 : Fin 510), (4 : Fin 510)) ∈ edges ∧
    ((0 : Fin 510), (4 : Fin 510)) ∈ edges := by
  decide +kernel

theorem no_four_colouring : ¬ ∃ colour : Fin 510 → Fin 4, ∀ e ∈ edges, colour e.1 ≠ colour e.2 := by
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
  exact no_colouring_of_refutation 510 4 edgesNat fixedCols (core_eq ▸ coreUnsat) colN hcol hE hF

/-- Five colours are necessary for the unrestricted plane. -/
theorem plane_chromatic_ge_five : ((4 + 1 : ℕ) : ℕ∞) ≤ planeGraph.chromaticNumber :=
  chromatic_lower_of_tower_witness [3, 5, 11]
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> norm_num)
    510 4 pt edges edges_unit no_four_colouring

#print axioms core_eq
#print axioms no_four_colouring
#print axioms plane_chromatic_ge_five

end HN.G510
