import RawAssertions

namespace CaseCNF.RawCircuit

/-- A define-fun stores the literal of its body. The sign is part of the key,
so even an AND represented by a negated OR needs no extra variable or clause.
Returning the positive constant makes the enclosing assertion a no-op. -/
def remember [DecidableEq κ] (key : Bool → κ) (x : Signal κ) : Build κ Lit := do
  let l ← x
  fun s => (positiveConstant, {s with names := setAt s.names (key l.2) (some l.1)})

def recall [DecidableEq κ] (key : Bool → κ) : Signal κ := fun s =>
  if (s.names (key true)).isSome then atom (key true) s else neg (atom (key false)) s

theorem remember_correct [DecidableEq κ] {g : κ → Bool} {key : Bool → κ} {x v}
    (hk : ∀ sign, g (key sign) = (v == sign)) (hx : Result (represents v) x g) :
    Result (represents true) (remember key x) g := by
  intro s a h
  apply runs_bind (hx s a h)
  intro l t b ht _ _ hl
  refine ⟨b,⟨ht.positive,ht.constant,?_,ht.clauses⟩,le_rfl,fun _ _ => rfl,lit_constant ht true⟩
  intro name i hi
  by_cases he : name = key l.2
  · change setAt t.names (key l.2) (some l.1) name = some i at hi
    simp [setAt,he] at hi
    subst i
    refine ⟨hl.1,?_⟩
    rw [he,hk,←hl.2]
    simp only [litValue]
    cases l.2 <;> cases b l.1 <;> rfl
  · exact ht.names name i (by simpa [setAt,he] using hi)

theorem recall_correct [DecidableEq κ] {g : κ → Bool} {key : Bool → κ} {v : Bool}
    (hk : ∀ sign, g (key sign) = (v == sign)) :
    Result (represents v) (recall key) g := by
  intro s a h
  by_cases he : (s.names (key true)).isSome = true
  · simpa [Runs,recall,he,hk] using atom_correct g (key true) s a h
  · have hh := neg_correct (atom_correct g (key false)) s a h
    simpa [Runs,recall,he,hk] using hh

#print axioms remember_correct
#print axioms recall_correct

end CaseCNF.RawCircuit
