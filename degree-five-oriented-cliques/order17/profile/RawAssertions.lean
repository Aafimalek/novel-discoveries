import RawCardinality

open Std.Sat

namespace CaseCNF.RawCircuit

/-- Evaluate each operand once, emit the two implications and AND their literals. -/
def iffGate (x y : Signal κ) : Build κ Lit := do
  let l ← x
  let r ← y
  let a ← gate [l.negate,r]
  let b ← gate [l,r.negate]
  andLits [a,b]

theorem iff_correct {g : κ → Bool} {x y : Signal κ} {u v : Bool}
    (hx : Result (represents u) x g) (hy : Result (represents v) y g) :
    Result (represents (u == v)) (iffGate x y) g := by
  intro s a h
  apply runs_bind (hx s a h)
  intro l t b ht _ _ hl
  apply runs_bind (hy t b ht)
  intro r w c hw hn ha hr
  have hl' := transport_literal hn ha hl
  apply runs_bind (gate_correct hw (lits_cons (lit_neg hl') (lits_cons hr (lits_nil _ _))))
  intro left z d hz hn' ha' hleft
  have ls := lits_cons (transport_literal hn' ha' hl') (lits_cons (lit_neg (transport_literal hn' ha' hr)) (lits_nil _ _))
  apply runs_bind (gate_correct hz ls)
  intro right e f he hne hae hright
  have hc := andLits_correct he (lits_cons (transport_literal hne hae hleft) (lits_cons hright (lits_nil _ _)))
  have ident : [[!u,v].any id,[u,!v].any id].all id = (u == v) := by cases u <;> cases v <;> decide
  rwa [ident] at hc

def requireAll : List (Signal κ) → Build κ Unit
  | [] => pure ()
  | x :: xs => do
    assertion (← x)
    requireAll xs

theorem requireAll_correct {g : κ → Bool} {xs : List (Signal κ)} {vs : List Bool}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) (ok : ∀ b ∈ vs, b = true) :
    Result (fun _ _ _ => True) (requireAll xs) g := by
  intro s a hv
  induction h generalizing s a with
  | nil => exact runs_pure hv trivial
  | @cons x v xs vs hx ht ih =>
    have hh := ok v (by simp)
    subst v
    apply runs_bind (hx s a hv)
    intro l t b hvalid _ _ hl
    have ha : Runs g t b (assertion l) (fun _ _ _ => True) := by
      refine ⟨b,?_⟩
      have hc := assertion_correct hvalid hl
      by_cases he : l = positiveConstant <;>
        simp only [assertion,he,if_true,if_false] at hc ⊢ <;> exact ⟨hc,le_rfl,fun _ _ => rfl,trivial⟩
    apply runs_bind ha
    exact fun _ _ _ hnew _ _ _ => ih (fun v hm => ok v (List.mem_cons_of_mem _ hm)) _ _ hnew

def compile (xs : List (Signal κ)) : CNF Nat := ((requireAll xs start).2.reversed).reverse

theorem compile_sat {g : κ → Bool} {xs : List (Signal κ)} {vs : List Bool}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) (ok : ∀ b ∈ vs, b = true) :
    ∃ a, (compile xs).Sat a := by
  obtain ⟨a,ha⟩ := requireAll_correct h ok start _ (valid_start g)
  cases he : requireAll xs start with | mk x t =>
    rw [he] at ha
    simpa [compile,he] using (show ∃ a, CNF.Sat a t.reversed.reverse from ⟨a,ha.1.clauses a (fun _ _ => rfl)⟩)

#print axioms compile_sat

end CaseCNF.RawCircuit
