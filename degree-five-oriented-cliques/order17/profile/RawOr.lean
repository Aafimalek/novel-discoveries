import OrGate
import Mathlib.Data.List.Dedup

open Std.Sat

namespace CaseCNF

abbrev Lit := Literal Nat

def litValue (asg : Nat → Bool) (l : Lit) := asg l.1 == l.2

def positiveConstant : Lit := (0,true)
def negativeConstant : Lit := (0,false)

/-- The raw emitter either returns an existing signed literal or allocates
one gate. Input order here determines the order of the DIMACS clauses. -/
inductive OrPlan
  | alias (l : Lit)
  | fresh (xs : CNF.Clause Nat)

def cleanInputs (xs : CNF.Clause Nat) : CNF.Clause Nat :=
  ((xs.filter (· != negativeConstant)).reverse.dedup).reverse

def planOr (xs : CNF.Clause Nat) : OrPlan :=
  let ys := cleanInputs xs
  if positiveConstant ∈ xs then .alias positiveConstant
  else if ys.any (fun l => decide (l.negate ∈ ys)) then .alias positiveConstant
  else match ys with
    | [] => .alias negativeConstant
    | [y] => .alias y
    | _ => .fresh ys

def OrPlan.output (p : OrPlan) (n : Nat) : Lit :=
  match p with | .alias l => l | .fresh _ => (n,true)

def OrPlan.cnf (p : OrPlan) (n : Nat) : CNF Nat :=
  match p with | .alias _ => [] | .fresh ys => orGate n ys

private theorem clean_mem {xs : CNF.Clause Nat} {l : Lit} :
    l ∈ cleanInputs xs ↔ l ∈ xs ∧ l ≠ negativeConstant := by simp [cleanInputs]

private theorem clean_eval (xs : CNF.Clause Nat) (asg : Nat → Bool) (hc : asg 0 = true) :
    (cleanInputs xs : CNF.Clause Nat).eval asg = xs.eval asg := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.Clause.eval, List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hv⟩
    exact ⟨l,(clean_mem.mp hl).1,hv⟩
  · rintro ⟨l,hl,hv⟩
    refine ⟨l, clean_mem.mpr ⟨hl,?_⟩,hv⟩
    rintro rfl
    simp [negativeConstant,hc] at hv

private theorem complementary (asg : Nat → Bool) (xs : CNF.Clause Nat) (l : Lit)
    (hp : l ∈ xs) (hn : l.negate ∈ xs) : xs.eval asg = true := by
  apply List.any_eq_true.mpr
  rcases l with ⟨n,b⟩
  by_cases h : asg n = b
  · exact ⟨(n,b),hp,by simp [h]⟩
  · exact ⟨Literal.negate (n,b),hn,by cases b <;> cases ha : asg n <;> simp_all [Literal.negate]⟩

/-- The aliases implement all four raw shortcuts. Nontrivial ORs retain
the exact first-occurrence order of their signed inputs. -/
theorem planOr_correct (xs : CNF.Clause Nat) (asg : Nat → Bool) (hc : asg 0 = true) :
    match planOr xs with
    | .alias l => litValue asg l = xs.eval asg
    | .fresh ys => ys.eval asg = xs.eval asg := by
  by_cases hp : positiveConstant ∈ xs
  · have hx : xs.eval asg = true := List.any_eq_true.mpr
      ⟨positiveConstant,hp,by simp [positiveConstant,hc]⟩
    simp only [planOr, hp, if_true]
    simp [litValue,positiveConstant,hc,hx]
  · by_cases hn : (cleanInputs xs).any (fun l => decide (l.negate ∈ cleanInputs xs)) = true
    · obtain ⟨l,hl,hl'⟩ := List.any_eq_true.mp hn
      have hh := complementary asg (cleanInputs xs) l hl (of_decide_eq_true hl')
      rw [clean_eval xs asg hc] at hh
      simp only [planOr, hp, if_false, hn, if_true]
      simp [litValue,positiveConstant,hc,hh]
    · simp only [planOr, hp, if_false, hn]
      have hy := clean_eval xs asg hc
      cases he : cleanInputs xs with
      | nil => simpa [he,litValue,negativeConstant,hc,CNF.Clause.eval] using hy
      | cons a rest =>
        cases rest with
        | nil => simpa [he,litValue,CNF.Clause.eval] using hy
        | cons b tail => simpa [he] using hy

theorem freshInputs_mem {xs ys : CNF.Clause Nat} (h : planOr xs = .fresh ys) :
    ∀ l ∈ ys, l ∈ xs := by
  simp only [planOr] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  intro l hl
  exact (clean_mem.mp hl).1

#print axioms planOr_correct

end CaseCNF
