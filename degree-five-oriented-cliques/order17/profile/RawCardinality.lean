import RawCombinators

open Std.Sat

namespace CaseCNF.RawCircuit

abbrev Counts := Nat → Lit

def blank : Counts := fun i => (0,decide (i = 0))

def fill (old : Counts) (bit : Lit) : Nat → Build κ Counts
  | 0 => pure blank
  | i+1 => do
    let row ← fill old bit i
    let hit ← andLits [old i,bit]
    let level ← gate [old (i+1),hit]
    return setAt row (i+1) level

def countAll (k : Nat) (old : Counts) : List (Signal κ) → Build κ Counts
  | [] => pure old
  | x :: xs => do
    let bit ← x
    let row ← fill old bit (k+1)
    countAll k row xs

inductive Bound where | ge | le | eq

def pb (op : Bound) (k : Nat) (xs : List (Signal κ)) : Build κ Lit := do
  let counts ← countAll k blank xs
  match op with
  | .ge => pure (counts k)
  | .le => pure (counts (k+1)).negate
  | .eq => andLits [counts k,(counts (k+1)).negate]

def thresholds (limit count : Nat) (row : Counts) (n : Nat) (a : Nat → Bool) :=
  ∀ i, i ≤ limit → represents (decide (i ≤ count)) (row i) n a

private theorem extend_thresholds {k count row n m a b} (hn : n ≤ m) (ha : agrees n a b)
    (h : thresholds k count row n a) : thresholds k count row m b :=
  fun i hi => transport_literal hn ha (h i hi)

private theorem blank_ok {s : Store κ} {g a} (hv : Valid s g a) (k : Nat) :
    thresholds k 0 blank s.next a := by
  intro i _
  simpa [blank] using lit_constant hv (decide (i = 0))

private theorem threshold_step (i count : Nat) (b : Bool) :
    (decide (i+1 ≤ count) || (decide (i ≤ count) && b)) = decide (i+1 ≤ count + b.toNat) := by
  cases b <;> simp [Bool.toNat] <;> omega

private theorem fill_correct {s : Store κ} {g a old bit k count b} (hv : Valid s g a)
    (hs : thresholds k count old s.next a) (hb : represents b bit s.next a) (i : Nat) (hi : i ≤ k) :
    Runs g s a (fill old bit i) (thresholds i (count+b.toNat)) := by
  induction i with
  | zero =>
    apply runs_pure hv
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [blank] using lit_constant hv true
  | succ i ih =>
    apply runs_bind (ih (by omega))
    intro row t a' ht hle ha hr
    have old' := extend_thresholds hle ha hs
    have bit' := transport_literal hle ha hb
    apply runs_bind (andLits_correct ht (lits_cons (old' i (by omega)) (lits_cons bit' (lits_nil _ _))))
    intro hit u c hu hle' ha' hh
    have prev := transport_literal hle' ha' (old' (i+1) hi)
    apply runs_bind (gate_correct hu (lits_cons prev (lits_cons hh (lits_nil _ _))))
    intro level v d hvalid hle'' ha'' hlevel
    apply runs_pure hvalid
    intro j hj
    by_cases hj' : j = i+1
    · subst j
      simp only [setAt,if_pos rfl]
      rw [←threshold_step]
      simpa only [List.all_cons,List.any_cons,List.all_nil,List.any_nil,id_eq,Bool.and_true,
        Bool.or_false] using hlevel
    · simp only [setAt,hj',if_false]
      exact transport_literal hle'' ha'' (transport_literal hle' ha' (hr j (by omega)))

private theorem countAll_correct {xs : List (Signal κ)} {vs : List Bool} {g : κ → Bool}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) (k : Nat)
    {s a count old} (hv : Valid s g a) (hr : thresholds (k+1) count old s.next a) :
    Runs g s a (countAll k old xs) (thresholds (k+1) (count+vs.countP id)) := by
  induction h generalizing s a count old with
  | nil => exact runs_pure hv (by simpa using hr)
  | @cons x v xs vs hx ht ih =>
    apply runs_bind (hx s a hv)
    intro bit t b ht' hle ha hb
    apply runs_bind (fill_correct ht' (extend_thresholds hle ha hr) hb (k+1) le_rfl)
    intro row u c hu _ _ hh
    have he : count+(v::vs).countP id = count+v.toNat+vs.countP id := by
      cases v <;> simp [List.countP_cons,Bool.toNat] <;> omega
    rw [he]
    exact ih hu hh

def boundValue (op : Bound) (k n : Nat) : Bool := match op with
  | .ge => decide (k ≤ n)
  | .le => decide (n ≤ k)
  | .eq => decide (n = k)

theorem pb_correct {xs : List (Signal κ)} {vs : List Bool} {g : κ → Bool}
    (h : List.Forall₂ (fun x v => Result (represents v) x g) xs vs) (op : Bound) (k : Nat) :
    Result (represents (boundValue op k (vs.countP id))) (pb op k xs) g := by
  intro s a hv
  apply runs_bind (countAll_correct h k hv (blank_ok hv (k+1)))
  intro row t b ht _ _ hr
  simp only [Nat.zero_add] at hr
  have high := lit_neg (hr (k+1) le_rfl)
  have he : (!decide (k+1 ≤ vs.countP id)) = decide (vs.countP id ≤ k) := by
    by_cases hk : k+1 ≤ vs.countP id <;> simp [hk,show (vs.countP id ≤ k) ↔ ¬ k+1 ≤ vs.countP id by omega]
  rw [he] at high
  cases op with
  | ge => exact runs_pure ht (hr k (by omega))
  | le => exact runs_pure ht high
  | eq =>
    have hc := andLits_correct ht (lits_cons (hr k (by omega)) (lits_cons high (lits_nil _ _)))
    have heq : [decide (k ≤ vs.countP id), decide (vs.countP id ≤ k)].all id = decide (vs.countP id = k) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simpa only [heq,boundValue] using hc

#print axioms pb_correct

end CaseCNF.RawCircuit
