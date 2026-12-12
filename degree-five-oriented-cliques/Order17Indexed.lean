import Order17CompilerSteps
import Order17Ledger

open CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

def Job.program (job : Job) : Program :=
  match job.leaf with
  | .unit | .base => baseAssertions rawOps job.s job.row
  | .strong => strongProgram job.s job.row
  | .surplus z => surplusProgram job.s job.row z
  | .cube z c => cubeProgram job.s job.idx job.row z c

theorem Job.compiled (job : Job) : compile job.program = job.formula := by
  obtain ⟨s,i,r,l⟩ := job
  cases l <;> rfl

/-- Index the kernel's own ledger. No ordering of external files is assumed. -/
def programAt (i : Nat) : Program := ((ledger[i]?).map Job.program).getD []

def Refuted (i : Nat) : Prop := (compile (programAt i)).Unsat

/-- Half-open intervals allow separate batches of checked proofs to be
assembled without reducing a single expression containing the full ledger. -/
def RefutedRange (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Refuted i

theorem Refuted.single {i} (h : Refuted i) : RefutedRange i (i+1) := by
  intro j hj hk
  exact (show i = j by omega) ▸ h

theorem RefutedRange.join {lo mid hi} (l : RefutedRange lo mid) (r : RefutedRange mid hi) :
    RefutedRange lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact l i hlo h
  · exact r i (Nat.le_of_not_lt h) hhi

theorem RefutedRange.ledger_unsat (h : RefutedRange 0 299) :
    ∀ job ∈ ledger, job.formula.Unsat := by
  intro job hj
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hj
  have hr := h i (Nat.zero_le _) (hi.trans_eq ledger_size)
  unfold Refuted programAt at hr
  rw [List.getElem?_eq_getElem hi,he] at hr
  change (compile job.program).Unsat at hr
  rwa [Job.compiled] at hr

/-- Move a checked state across rows after proving equality of their
source prefixes. The rest of each program may be different. -/
theorem reuse_snapshot {xs ys : Program} {i n names blocks}
    (h : Snapshot xs i n names blocks) (eq : ys.take i = xs.take i) :
    Snapshot ys i n names blocks := by
  unfold Snapshot cursor at *
  rw [eq]
  exact h

#print axioms reuse_snapshot
#print axioms RefutedRange.ledger_unsat

end DegreeFiveOClique.Census
