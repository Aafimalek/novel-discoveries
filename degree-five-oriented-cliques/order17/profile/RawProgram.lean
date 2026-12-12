import RawOr
import Std.Sat.CNF.Relabel

open Std.Sat

namespace CaseCNF

/-- Source registers are separate from DIMACS variables. A negative source
register denotes negation, so AND uses the same OR emitter as the archive. -/
inductive Instruction (α : Type) where
  | input (dst : Nat) (key : α)
  | disj (dst : Nat) (args : List Lit)
  | require (arg : Lit)

structure RawState (α : Type) where
  next : Nat
  named : α → Option Nat
  registers : Nat → Lit
  clauses : CNF Nat

def initialState : RawState α :=
  ⟨1, fun _ => none, fun _ => negativeConstant, [[positiveConstant]]⟩

def setAt [DecidableEq ι] (map : ι → β) (i : ι) (b : β) :=
  fun j => if j = i then b else map j

def readReg (regs : Nat → Lit) (l : Lit) : Lit :=
  if l.2 then regs l.1 else (regs l.1).negate

def emit [DecidableEq α] (st : RawState α) : Instruction α → RawState α
  | .input dst key =>
    match st.named key with
    | some i => { st with registers := setAt st.registers dst (i,true) }
    | none => { st with next := st.next + 1, named := setAt st.named key (some st.next),
                         registers := setAt st.registers dst (st.next,true) }
  | .disj dst args =>
    let xs := args.map (readReg st.registers)
    match planOr xs with
    | .alias l => { st with registers := setAt st.registers dst l }
    | .fresh ys => { st with next := st.next + 1, registers := setAt st.registers dst (st.next,true),
                             clauses := st.clauses ++ orGate st.next ys }
  | .require arg =>
    let l := readReg st.registers arg
    if l = positiveConstant then st else { st with clauses := st.clauses ++ [[l]] }

def evalStep (g : α → Bool) (regs : Nat → Bool) : Instruction α → Nat → Bool
  | .input dst key => setAt regs dst (g key)
  | .disj dst args => setAt regs dst (args.any (litValue regs))
  | .require _ => regs

def accepts (g : α → Bool) (regs : Nat → Bool) : List (Instruction α) → Prop
  | [] => True
  | cmd :: tail => (match cmd with | .require l => litValue regs l = true | _ => True) ∧
      accepts g (evalStep g regs cmd) tail

def agrees (n : Nat) (old new : Nat → Bool) := ∀ i, i < n → new i = old i

/-- Clauses already emitted hold for every extension of the allocated
prefix. This permits proving soundness once for interleaved allocations
and assertions with the original numeric variable order. -/
structure Models (st : RawState α) (g : α → Bool) (regs asg : Nat → Bool) : Prop where
  positive : 0 < st.next
  constant : asg 0 = true
  names : ∀ x i, st.named x = some i → i < st.next ∧ asg i = g x
  refs : ∀ r, (st.registers r).1 < st.next ∧ litValue asg (st.registers r) = regs r
  clauses : ∀ next, agrees st.next asg next → st.clauses.Sat next

private theorem read_bound {st : RawState α} {g regs asg} (h : Models st g regs asg) (l : Lit) :
    (readReg st.registers l).1 < st.next := by
  rcases l with ⟨r,b⟩
  cases b <;> exact (h.refs r).1

private theorem read_value {st : RawState α} {g regs asg} (h : Models st g regs asg) (l : Lit) :
    litValue asg (readReg st.registers l) = litValue regs l := by
  rcases l with ⟨r,b⟩
  have he := (h.refs r).2
  cases b <;> cases hx : st.registers r with | mk v s =>
    cases s <;> cases ha : asg v <;> simp_all [readReg,litValue,Literal.negate]

private theorem eval_congr_on (xs : CNF.Clause Nat) {a b : Nat → Bool} {n : Nat}
    (hb : ∀ l ∈ xs, l.1 < n) (he : agrees n a b) : xs.eval b = xs.eval a := by
  apply CNF.Clause.eval_congr
  intro v hv
  rcases hv with hv | hv <;> exact he v (hb _ hv)

private theorem bind_ref (refs : Nat → Lit) (regs : Nat → Bool) (asg : Nat → Bool)
    (n dst : Nat) (lit : Lit) (val : Bool)
    (hr : ∀ r, (refs r).1 < n ∧ litValue asg (refs r) = regs r)
    (hb : lit.1 < n) (hv : litValue asg lit = val) :
    ∀ r, ((setAt refs dst lit) r).1 < n ∧
      litValue asg (setAt refs dst lit r) = setAt regs dst val r := by
  intro r
  by_cases h : r = dst <;> simp [setAt,h,hb,hv,hr]

private theorem step_models [DecidableEq α] (st : RawState α) (g : α → Bool)
    (regs asg : Nat → Bool) (h : Models st g regs asg) (cmd : Instruction α)
    (ok : match cmd with | .require l => litValue regs l = true | _ => True) :
    ∃ asg', Models (emit st cmd) g (evalStep g regs cmd) asg' := by
  let extend (b : Bool) := setAt asg st.next b
  have old (b) : agrees st.next asg (extend b) := fun i hi => by
    simp [extend,setAt,show i ≠ st.next by omega]
  have oldRefs (b r) : (st.registers r).1 < st.next+1 ∧
      litValue (extend b) (st.registers r) = regs r := by
    obtain ⟨hl,hr⟩ := h.refs r
    exact ⟨by omega, by simpa only [litValue, old b _ hl] using hr⟩
  have inherit (b) {a} (ha : agrees (st.next+1) (extend b) a) : agrees st.next asg a :=
    fun i hi => (ha i (by omega)).trans (old b i hi)
  cases cmd with
  | require l =>
    let q := readReg st.registers l
    have hq : litValue asg q = true := (read_value h l).trans ok
    by_cases he : q = positiveConstant
    · exact ⟨asg,by simpa [emit,evalStep,← show q = readReg st.registers l from rfl,he] using h⟩
    · refine ⟨asg, ?_⟩
      simp only [emit,← show q = readReg st.registers l from rfl,he,if_false,evalStep]
      refine ⟨h.positive,h.constant,h.names,h.refs,fun a ha => ?_⟩
      have hb : q.1 < st.next := read_bound h l
      have hh := ha q.1 hb
      change (st.clauses ++ [[q]]).eval a = true
      rw [CNF.eval_append, Bool.and_eq_true]
      exact ⟨h.clauses a ha, by simpa [CNF.eval,CNF.Clause.eval,litValue,hh] using hq⟩
  | input dst key =>
    cases hn : st.named key with
    | some i =>
      obtain ⟨hi,hv⟩ := h.names key i hn
      refine ⟨asg, ?_⟩
      simp only [emit,hn,evalStep]
      exact ⟨h.positive,h.constant,h.names,bind_ref _ _ _ _ _ _ _ h.refs hi
        (by simp [litValue,hv]), h.clauses⟩
    | none =>
      let b := g key
      refine ⟨extend b, ?_⟩
      simp only [emit,hn,evalStep]
      refine ⟨Nat.succ_pos _, (old b 0 h.positive).trans h.constant, ?_,
        bind_ref _ _ _ _ _ _ _ (oldRefs b) (by simp) (by simp [extend,setAt,litValue,b]), ?_⟩
      · intro x i hi
        by_cases he : x = key
        · simp [setAt,he] at hi
          subst i
          simp [extend,setAt,b,he]
        · obtain ⟨hb,hv⟩ := h.names x i (by simpa [setAt,he] using hi)
          exact ⟨Nat.lt_succ_of_lt hb,(old b i hb).trans hv⟩
      · exact fun a ha => h.clauses a (inherit b ha)
  | disj dst args =>
    let xs : CNF.Clause Nat := args.map (readReg st.registers)
    have hxs (l) (hl : l ∈ xs) : l.1 < st.next := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
      exact read_bound h a
    have hv : xs.eval asg = args.any (litValue regs) := by
      simp only [xs,CNF.Clause.eval,List.any_map,Function.comp_def]
      apply congrArg (List.any args)
      funext l
      exact read_value h l
    have hp := planOr_correct xs asg h.constant
    cases he : planOr xs with
    | «alias» l =>
      have hl : l.1 < st.next := by
        simp only [planOr] at he
        split at he
        · cases he; exact h.positive
        split at he
        · cases he; exact h.positive
        split at he
        · cases he; exact h.positive
        · rename_i y hy
          cases he
          apply hxs
          have : l ∈ cleanInputs xs := by simp [hy]
          exact (show l ∈ xs ∧ l ≠ negativeConstant by simpa [cleanInputs] using this).1
        · contradiction
      refine ⟨asg, ?_⟩
      simp only [emit,← show xs = args.map (readReg st.registers) from rfl,he,evalStep]
      rw [he] at hp
      exact ⟨h.positive,h.constant,h.names,bind_ref _ _ _ _ _ _ _ h.refs hl
        (hp.trans hv),h.clauses⟩
    | fresh ys =>
      let b := xs.eval asg
      have hy (l) (hl : l ∈ ys) : l.1 < st.next := hxs l (freshInputs_mem he l hl)
      rw [he] at hp
      refine ⟨extend b, ?_⟩
      simp only [emit,← show xs = args.map (readReg st.registers) from rfl,he,evalStep]
      refine ⟨Nat.succ_pos _,(old b 0 h.positive).trans h.constant, ?_,
        bind_ref _ _ _ _ _ _ _ (oldRefs b) (by simp) (by simp [extend,setAt,litValue,b,hv]), ?_⟩
      · intro x i hi
        obtain ⟨hb,hv⟩ := h.names x i hi
        exact ⟨Nat.lt_succ_of_lt hb,(old b i hb).trans hv⟩
      · intro a ha
        change (st.clauses ++ orGate st.next ys).eval a = true
        rw [CNF.eval_append, Bool.and_eq_true]
        refine ⟨h.clauses a (inherit b ha), orGate_sat a _ ys ?_⟩
        rw [eval_congr_on ys hy (inherit b ha),hp]
        simpa [extend,setAt] using ha st.next (Nat.lt_succ_self _)

theorem emit_satisfiable [DecidableEq α] (program : List (Instruction α)) (g : α → Bool)
    (hg : accepts g (fun _ => false) program) :
    ∃ asg, (program.foldl emit initialState).clauses.Sat asg := by
  have general (code : List (Instruction α)) (st : RawState α) (regs asg)
      (hm : Models st g regs asg) (ha : accepts g regs code) :
      ∃ a, (code.foldl emit st).clauses.Sat a := by
    induction code generalizing st regs asg with
    | nil => exact ⟨asg, hm.clauses asg (fun _ _ => rfl)⟩
    | cons cmd tail ih =>
      obtain ⟨a,he⟩ := step_models st g regs asg hm cmd ha.1
      exact ih _ _ _ he ha.2
  let a : Nat → Bool := (· == 0)
  apply general program initialState (fun _ => false) a _ hg
  refine ⟨Nat.zero_lt_one, rfl, by simp [initialState], by simp [initialState,negativeConstant,litValue,a], ?_⟩
  intro b hb
  have hz := hb 0 Nat.zero_lt_one
  simp [initialState,CNF.Sat,CNF.eval,CNF.Clause.eval,positiveConstant,hz,a]

#print axioms emit_satisfiable

end CaseCNF
