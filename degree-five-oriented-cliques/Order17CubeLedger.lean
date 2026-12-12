import Order17CubeData
import Order17Plans

namespace DegreeFiveOClique.Census

def archivedCubes (s idx : Nat) := (cubeData s idx).2.1

def checkedSplit (s idx : Nat) (row : CaseRow) (z : SearchBranch) : Bool :=
  match z.kind with
  | .cubes n =>
    let d := cubeData s idx
    decide ((archivedCubes s idx).length = n) && checkCubes s row d.1 d.2.1 d.2.2
  | _ => true

def checkedCubes (s : Nat) : Bool :=
  (List.range (table s).size).all fun idx =>
    match (table s)[idx]?, (plans s)[idx]? with
    | some row, some (.split zs) => zs.all (checkedSplit s idx row)
    | _, _ => true

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem cube_checks1 : checkedCubes 1 = true := by decide +kernel
theorem cube_checks2 : checkedCubes 2 = true := by decide +kernel

/-- All archived cube splits cover every feasible graph, allowing only
permutations within a block of equal continuation masks. -/
theorem order17_cube_cover {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    {idx : Nat} {zs : List SearchBranch} {z : SearchBranch} {n : Nat}
    (hr : (table s)[idx]? = some row) (hp : (plans s)[idx]? = some (.split zs))
    (hz : z ∈ zs) (hk : z.kind = .cubes n) :
    (archivedCubes s idx).length = n ∧ Covered B s row (archivedCubes s idx) := by
  have all : checkedCubes s = true := by
    rcases hs with rfl | rfl
    · exact cube_checks1
    · exact cube_checks2
  have hi := (Array.getElem?_eq_some_iff.mp hr).choose
  have chk := List.all_eq_true.mp all idx (List.mem_range.mpr hi)
  simp only [hr,hp] at chk
  have hc := List.all_eq_true.mp chk z hz
  simp only [checkedSplit,hk,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1,checkCubes_sound h p hd hc.2⟩

#print axioms order17_cube_cover

end DegreeFiveOClique.Census
