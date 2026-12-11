import RawProgram

open Std.Sat

namespace CaseCNF.RawCircuit

/-- The generator prepends emitted clauses in reverse order. Reversing once
at the end gives the archive order without repeatedly copying the prefix. -/
structure Store (κ : Type) where
  next : Nat
  names : κ → Option Nat
  reversed : CNF Nat

def start : Store κ := ⟨1,fun _ => none,[[positiveConstant]]⟩

abbrev Build (κ α : Type) := StateM (Store κ) α

def atom [DecidableEq κ] (key : κ) : Build κ Lit := fun s =>
  match s.names key with
  | some n => ((n,true),s)
  | none => ((s.next,true),{s with next := s.next+1,names := setAt s.names key (some s.next)})

def gate (xs : List Lit) : Build κ Lit := fun s =>
  match planOr xs with
  | .alias l => (l,s)
  | .fresh ys =>
    let t := {s with next := s.next+1, reversed := (orGate s.next ys).reverse ++ s.reversed}
    ((s.next,true),t)

def assertion (l : Lit) : Build κ Unit := fun s =>
  ((),if l = positiveConstant then s else {s with reversed := [l] :: s.reversed})

structure Valid (s : Store κ) (g : κ → Bool) (a : Nat → Bool) : Prop where
  positive : 0 < s.next
  constant : a 0 = true
  names : ∀ k i, s.names k = some i → i < s.next ∧ a i = g k
  clauses : ∀ b, agrees s.next a b → CNF.Sat b s.reversed.reverse

abbrev Post (α : Type) := α → Nat → (Nat → Bool) → Prop

def Runs (g : κ → Bool) (s : Store κ) (a : Nat → Bool) (act : Build κ α) (Q : Post α) :=
  ∃ b, let (x,t) := act s
    Valid t g b ∧ s.next ≤ t.next ∧ agrees s.next a b ∧ Q x t.next b

def Result (R : Post α) (act : Build κ α) (g : κ → Bool) :=
  ∀ s a, Valid s g a → Runs g s a act R

def represents (v : Bool) (l : Lit) (n : Nat) (a : Nat → Bool) :=
  l.1 < n ∧ litValue a l = v

def literals (vs : List Bool) (ls : List Lit) (n : Nat) (a : Nat → Bool) :=
  (∀ l ∈ ls, l.1 < n) ∧ ls.map (litValue a) = vs

private theorem refl_agrees (a : Nat → Bool) (n : Nat) : agrees n a a := fun _ _ => rfl

theorem transport_literal {n m a b l v} (hn : n ≤ m) (ha : agrees n a b)
    (h : represents v l n a) : represents v l m b :=
  ⟨lt_of_lt_of_le h.1 hn,by simpa only [litValue,ha _ h.1] using h.2⟩

theorem transport_list {n m a b ls vs} (hn : n ≤ m) (ha : agrees n a b)
    (h : literals vs ls n a) : literals vs ls m b :=
  ⟨fun l hl => lt_of_lt_of_le (h.1 l hl) hn,
   (List.map_congr_left (g := litValue a) (fun l hl => by simp only [litValue,ha _ (h.1 l hl)])).trans h.2⟩

theorem valid_start (g : κ → Bool) : Valid start g (· == 0) := by
  refine ⟨Nat.zero_lt_one,rfl,by simp [start],?_⟩
  intro b hb
  have hz := hb 0 Nat.zero_lt_one
  simp [start,CNF.Sat,CNF.eval,CNF.Clause.eval,positiveConstant,hz]

private def extend (a : Nat → Bool) (n : Nat) (v : Bool) := setAt a n v

private theorem old {a n} (v : Bool) : agrees n a (extend a n v) := fun i hi => by
  simp [extend,setAt,show i ≠ n by omega]

private theorem inherit_agrees {n a b} {v : Bool} (h : agrees (n+1) (extend a n v) b) :
    agrees n a b := fun i hi => (h i (by omega)).trans (old v i hi)

theorem atom_correct [DecidableEq κ] (g : κ → Bool) (k : κ) :
    Result (represents (g k)) (atom k) g := by
  intro s a h
  cases he : s.names k with
  | some i =>
    obtain ⟨hi,hv⟩ := h.names k i he
    exact ⟨a,by simpa [atom,he,represents,litValue,hv] using
      (show Valid s g a ∧ s.next ≤ s.next ∧ agrees s.next a a ∧ i < s.next from
        ⟨h,le_rfl,refl_agrees _ _,hi⟩)⟩
  | none =>
    let b := extend a s.next (g k)
    have ha : agrees s.next a b := old _
    refine ⟨b,?_⟩
    simp only [atom,he]
    refine ⟨⟨Nat.succ_pos _,(ha 0 h.positive).trans h.constant,?_,
      fun c hc => h.clauses c (inherit_agrees hc)⟩,Nat.le_succ _,ha,Nat.lt_succ_self _,?_⟩
    · intro x i hi
      by_cases eq : x = k
      · simp [setAt,eq] at hi
        subst i
        simp [b,extend,setAt,eq]
      · obtain ⟨hi',hv⟩ := h.names x i (by simpa [setAt,eq] using hi)
        exact ⟨Nat.lt_succ_of_lt hi',(ha i hi').trans hv⟩
    · simp [litValue,b,extend,setAt]

private theorem alias_bound {xs : List Lit} {l : Lit} {n : Nat} (he : planOr xs = .alias l)
    (hn : 0 < n) (hb : ∀ q ∈ xs, q.1 < n) : l.1 < n := by
  simp only [planOr] at he
  split at he
  · cases he; exact hn
  split at he
  · cases he; exact hn
  split at he
  · cases he; exact hn
  · rename_i _ hy
    cases he
    have hm : l ∈ cleanInputs xs := by simp [hy]
    exact hb _ (show l ∈ xs ∧ l ≠ negativeConstant by simpa [cleanInputs] using hm).1
  · contradiction

theorem gate_correct {xs : List Lit} {vs : List Bool} {s : Store κ} {a g}
    (h : Valid s g a) (inputs : literals vs xs s.next a) :
    Runs g s a (gate xs) (represents (vs.any id)) := by
  have hx : CNF.Clause.eval a xs = vs.any id := by
    rw [←inputs.2]; simp [CNF.Clause.eval,List.any_map,litValue,Function.comp_def]
  have hp := planOr_correct xs a h.constant
  cases he : planOr xs with
  | «alias» l =>
    rw [he] at hp
    exact ⟨a,by simpa only [gate,he] using
      (show Valid s g a ∧ s.next ≤ s.next ∧ agrees s.next a a ∧ represents (vs.any id) l s.next a from
        ⟨h,le_rfl,refl_agrees _ _,alias_bound he h.positive inputs.1,hp.trans hx⟩)⟩
  | fresh ys =>
    rw [he] at hp
    let b := extend a s.next (vs.any id)
    have ha : agrees s.next a b := old _
    refine ⟨b,?_⟩
    simp only [gate,he]
    refine ⟨⟨Nat.succ_pos _,(ha 0 h.positive).trans h.constant,?_,?_⟩,
      Nat.le_succ _,ha,Nat.lt_succ_self _,by simp [litValue,b,extend,setAt]⟩
    · intro k i hi
      obtain ⟨hi',hv⟩ := h.names k i hi
      exact ⟨Nat.lt_succ_of_lt hi',(ha i hi').trans hv⟩
    · intro c hc
      have orig : agrees s.next a c := inherit_agrees hc
      have hy : (ys : CNF.Clause Nat).eval c = ys.eval a := by
        apply CNF.Clause.eval_congr
        intro v hv
        rcases hv with hv | hv <;> exact orig _ (inputs.1 _ (freshInputs_mem he _ hv))
      have hout := hc s.next (Nat.lt_succ_self _)
      simp only [List.reverse_append,List.reverse_reverse,CNF.Sat,CNF.eval_append,Bool.and_eq_true]
      refine ⟨h.clauses c orig,orGate_sat c _ ys ?_⟩
      rw [hy,hp,hx]
      simpa [b,extend,setAt] using hout

theorem assertion_correct {s : Store κ} {g a l} (h : Valid s g a) (hl : represents true l s.next a) :
    Valid ((assertion l) s).2 g a := by
  by_cases he : l = positiveConstant
  · simpa [assertion,he] using h
  · simp only [assertion,he,if_false]
    refine ⟨h.positive,h.constant,h.names,?_⟩
    intro b hb
    simp only [List.reverse_cons,CNF.Sat,CNF.eval_append,Bool.and_eq_true]
    exact ⟨h.clauses b hb,by simpa [CNF.eval,CNF.Clause.eval,litValue,hb _ hl.1] using hl.2⟩

end CaseCNF.RawCircuit
