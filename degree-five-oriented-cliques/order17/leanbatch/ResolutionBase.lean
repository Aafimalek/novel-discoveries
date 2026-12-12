import Std.Sat.CNF

open Std.Sat

private theorem eval_weaken (asg : Nat → Bool) (C E : CNF.Clause Nat)
    (h : C.eval asg = true) (hSub : C.all (fun q => E.contains q) = true) :
    E.eval asg = true := by
  unfold CNF.Clause.eval at h ⊢
  obtain ⟨q, hq, hval⟩ := List.any_eq_true.mp h
  have hc : E.contains q = true := List.all_eq_true.mp hSub q hq
  exact List.any_eq_true.mpr ⟨q, by simpa using hc, hval⟩

private theorem eval_side (asg : Nat → Bool) (C E : CNF.Clause Nat)
    (v : Nat) (b : Bool) (hv : asg v ≠ b)
    (h : C.eval asg = true)
    (hSub : C.all (fun q => (q == (v,b)) || E.contains q) = true) :
    E.eval asg = true := by
  unfold CNF.Clause.eval at h ⊢
  obtain ⟨q, hq, hval⟩ := List.any_eq_true.mp h
  have hn : q ≠ (v,b) := by
    intro e
    subst q
    exact hv (by simpa using hval)
  have hc : E.contains q = true := by
    have he := List.all_eq_true.mp hSub q hq
    simpa [hn] using he
  exact List.any_eq_true.mpr ⟨q, by simpa using hc, hval⟩

private theorem eval_resolve (asg : Nat → Bool) (v : Nat)
    (C D E : CNF.Clause Nat) (hC : C.eval asg = true)
    (hD : D.eval asg = true)
    (hLeft : C.all (fun q => (q == (v,true)) || E.contains q) = true)
    (hRight : D.all (fun q => (q == (v,false)) || E.contains q) = true) :
    E.eval asg = true := by
  cases h : asg v with
  | false => exact eval_side asg C E v true (by simp [h]) hC hLeft
  | true => exact eval_side asg D E v false (by simp [h]) hD hRight

/-- A checked core refutes any input CNF containing every core clause.
This lemma does not, by itself, establish the concrete membership bridge. -/
theorem cnfUnsat_mono (core input : CNF Nat)
    (h : core.Unsat) (sub : ∀ C ∈ core, C ∈ input) : input.Unsat := by
  intro asg
  cases hs : input.eval asg with
  | false => rfl
  | true =>
    have ht : ∀ C ∈ input, C.eval asg = true := List.all_eq_true.mp hs
    have hk : core.eval asg = true :=
      List.all_eq_true.mpr (fun C hc => ht C (sub C hc))
    rw [h asg] at hk
    contradiction
