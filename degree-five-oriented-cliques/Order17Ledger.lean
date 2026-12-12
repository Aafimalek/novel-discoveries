import Main
import Order17BranchCover
import Order17StrongCNF
import Order17CubeCNF

open Std.Sat

namespace DegreeFiveOClique.Census

/-- A leaf specifies the source of its CNF, independently of how a solver
found or compressed the refutation. -/
inductive Leaf where
  | unit | base | strong
  | surplus (branch : SearchBranch)
  | cube (branch : SearchBranch) (pins : Cube)

structure Job where
  s : Nat
  idx : Nat
  row : CaseRow
  leaf : Leaf

def Job.formula (job : Job) : CNF Nat :=
  match job.leaf with
  | .unit | .base => baseCNF job.s job.row
  | .strong => strongCNF job.s job.row
  | .surplus z => surplusCNF job.s job.row z
  | .cube z c => cubeCNF job.s job.idx job.row z c

def splitLeaves (s idx : Nat) (z : SearchBranch) : List Leaf :=
  match z.kind with
  | .pilot | .final => [.surplus z]
  | .cubes _ => (archivedCubes s idx).map (.cube z)

def leaves (s idx : Nat) : RowPlan → List Leaf
  | .unit => [.unit]
  | .base => [.base]
  | .strong => [.strong]
  | .split zs => zs.flatMap (splitLeaves s idx)

def rowJobs (s idx : Nat) : List Job :=
  match (table s)[idx]?, (plans s)[idx]? with
  | some row, some plan => (leaves s idx plan).map (Job.mk s idx row)
  | _, _ => []

def ledger : List Job :=
  [1,2].flatMap fun s => (List.range (table s).size).flatMap (rowJobs s)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem ledger_size : ledger.length = 299 := by decide +kernel

theorem ledger_member {s idx : Nat} {row plan leaf}
    (hs : s = 1 ∨ s = 2) (hr : (table s)[idx]? = some row) (hp : (plans s)[idx]? = some plan)
    (hl : leaf ∈ leaves s idx plan) : Job.mk s idx row leaf ∈ ledger := by
  have hi := (Array.getElem?_eq_some_iff.mp hr).choose
  refine List.mem_flatMap.mpr ⟨s,by simpa using hs,List.mem_flatMap.mpr
    ⟨idx,List.mem_range.mpr hi,?_⟩⟩
  simp only [rowJobs,hr,hp]
  exact List.mem_map.mpr ⟨leaf,hl,rfl⟩

/-- The graph-to-formula reduction. No solver or certificate hypotheses. -/
theorem order17_ledger_sat {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ job ∈ ledger, ∃ a, job.formula.Sat a := by
  obtain ⟨s,idx,row,plan,B,hs,hr,hp,hB,hdeg,p,hm,base⟩ := order17_branch_cover A h hn hd
  cases plan with
  | unit => exact ⟨_,ledger_member (leaf := .unit) hs hr hp (by simp [leaves]),base⟩
  | base => exact ⟨_,ledger_member (leaf := .base) hs hr hp (by simp [leaves]),base⟩
  | strong => exact ⟨_,ledger_member (leaf := .strong) hs hr hp (by simp [leaves]),
      strongCNF_sat hB hs p hdeg⟩
  | split zs =>
    obtain ⟨z,hz,hf,hc⟩ := hm
    have add (l : Leaf) (hl : l ∈ splitLeaves s idx z) : Job.mk s idx row l ∈ ledger :=
      ledger_member hs hr hp (List.mem_flatMap.mpr ⟨z,hz,hl⟩)
    cases hk : z.kind with
    | pilot | final =>
      exact ⟨_,add (.surplus z) (by simp [splitLeaves,hk]),surplusCNF_sat hB hs p hdeg hf hc⟩
    | cubes n =>
      obtain ⟨c,hc,ha⟩ := covered_cube_sat hB hs p hdeg hr hp hz hk hf hc
      exact ⟨_,add (.cube z c) (by rw [splitLeaves,hk]; exact List.mem_map_of_mem hc),ha⟩

/-- Conditional reduction only. Every refutation here must be for the actual
generated formula attached to the job. -/
theorem bound_of_ledger_unsat (closed : ∀ job ∈ ledger, job.formula.Unsat)
    {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Bool) (h : Oclique A)
    (hd : ∀ v, inD A v + outD A v ≤ 5) : Fintype.card V ≤ 16 := by
  have hu := upper17 A h hd
  by_contra hn
  obtain ⟨job,hm,a,ha⟩ := order17_ledger_sat A h (by omega) (by
    intro v
    rw [add_comm]
    exact hd v)
  have hf := closed job hm a
  rw [CNF.sat_def] at ha
  rw [ha] at hf
  contradiction

#print axioms ledger_size
#print axioms order17_ledger_sat
#print axioms bound_of_ledger_unsat

end DegreeFiveOClique.Census
