import RawCircuit

open Std.Sat

namespace CaseCNF.RawCircuit


theorem runs_pure {g : κ → Bool} {s a x} {Q : Post α} (h : Valid s g a) (hq : Q x s.next a) :
    Runs g s a (pure x) Q := ⟨a,h,le_rfl,fun _ _ => rfl,hq⟩

theorem runs_bind {g : κ → Bool} {s a} {first : Build κ α} {next : α → Build κ β}
    {P : Post α} {Q : Post β} (h : Runs g s a first P)
    (hk : ∀ x t b, Valid t g b → s.next ≤ t.next → agrees s.next a b → P x t.next b →
      Runs g t b (next x) Q) : Runs g s a (first >>= next) Q := by
  obtain ⟨b,h⟩ := h
  cases he : first s with | mk x t =>
    rw [he] at h
    obtain ⟨hv,hn,ha,hp⟩ := h
    obtain ⟨c,hc⟩ := hk x t b hv hn ha hp
    cases he' : next x t with | mk y u =>
      rw [he'] at hc
      obtain ⟨hv',hn',ha',hq⟩ := hc
      refine ⟨c,?_⟩
      change (let (w,z) := next (first s).1 (first s).2; _)
      simp only [he,he']
      exact ⟨hv',hn.trans hn',fun i hi => (ha' i (lt_of_lt_of_le hi hn)).trans (ha i hi),hq⟩

theorem lit_neg {b l n a} (h : represents b l n a) : represents (!b) l.negate n a := by
  obtain ⟨v,s⟩ := l
  obtain ⟨hb,hv⟩ := h
  exact ⟨hb,by cases s <;> cases he : a v <;> simp_all [litValue,Literal.negate]⟩

theorem lit_constant {s : Store κ} {a g} (h : Valid s g a) (b : Bool) :
    represents b (0,b) s.next a := ⟨h.positive,by cases b <;> simp [litValue,h.constant]⟩

theorem lits_nil (n a) : literals [] [] n a := ⟨by simp,rfl⟩

theorem lits_cons {l v ls vs n a} (h : represents v l n a) (ht : literals vs ls n a) :
    literals (v :: vs) (l :: ls) n a := by
  exact ⟨fun k hk => (List.mem_cons.mp hk).elim (fun he => he ▸ h.1) (ht.1 k),
    by simp only [List.map_cons,h.2,ht.2]⟩

theorem lits_neg {ls vs n a} (h : literals vs ls n a) :
    literals (vs.map (!·)) (ls.map Literal.negate) n a := by
  refine ⟨?_,?_⟩
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact h.1 l hl
  · rw [←h.2,List.map_map,List.map_map]
    apply List.map_congr_left
    intro l hl
    exact (lit_neg (b := litValue a l) (show represents _ l n a from ⟨h.1 l hl,rfl⟩)).2

abbrev Signal (κ : Type) := Build κ Lit

def neg (x : Signal κ) : Build κ Lit := do return (← x).negate

def collect : List (Signal κ) → Build κ (List Lit)
  | [] => pure []
  | x :: xs => do
    let h ← x
    let t ← collect xs
    return h :: t

def disj (xs : List (Signal κ)) : Build κ Lit := do gate (← collect xs)

def andLits (ls : List Lit) : Build κ Lit := do return (← gate (ls.map Literal.negate)).negate

def conj (xs : List (Signal κ)) : Build κ Lit := do andLits (← collect xs)

theorem neg_correct {g : κ → Bool} {x : Signal κ} {v} (h : Result (represents v) x g) :
    Result (represents (!v)) (neg x) g := by
  intro s a hv
  apply runs_bind (h s a hv)
  exact fun _ _ _ hv' _ _ hx => runs_pure hv' (lit_neg hx)

theorem collect_correct {g : κ → Bool} {xs : List (Signal κ)} {vs}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) :
    Result (literals vs) (collect xs) g := by
  intro s a hv
  induction h generalizing s a with
  | nil => exact runs_pure hv (lits_nil _ _)
  | cons hx ht ih =>
    apply runs_bind (hx s a hv)
    intro l t b ht' _ _ hl
    apply runs_bind (ih t b ht')
    intro ls u c hu hle ha hls
    exact runs_pure hu (lits_cons (transport_literal hle ha hl) hls)

theorem andLits_correct {g : κ → Bool} {s a ls vs}
    (hv : Valid s g a) (h : literals vs ls s.next a) :
    Runs g s a (andLits ls) (represents (vs.all id)) := by
  apply runs_bind (gate_correct hv (lits_neg h))
  intro l t b ht _ _ hl
  apply runs_pure ht
  have he : (!((vs.map (!·)).any id)) = vs.all id := by
    clear h hl
    induction vs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp_all
  rw [←he]
  exact lit_neg hl

theorem disj_correct {g : κ → Bool} {xs : List (Signal κ)} {vs}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) :
    Result (represents (vs.any id)) (disj xs) g := by
  intro s a hv
  apply runs_bind (collect_correct h s a hv)
  exact fun _ _ _ ht _ _ hl => gate_correct ht hl

theorem conj_correct {g : κ → Bool} {xs : List (Signal κ)} {vs}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) :
    Result (represents (vs.all id)) (conj xs) g := by
  intro s a hv
  apply runs_bind (collect_correct h s a hv)
  exact fun _ _ _ ht _ _ hl => andLits_correct ht hl

end CaseCNF.RawCircuit
