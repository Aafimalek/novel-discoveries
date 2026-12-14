import Order17BaseCNF
import Order17Support

open Std.Sat
open CaseCNF CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

abbrev Program := List (Signal Input)
abbrev BlocksCNF := List (CNF Nat)

/-- Execute one assertion, keeping all older clauses as a shared tail. -/
def advance (xs : Program) (i : Nat) (s : Store Input) : Store Input :=
  let (l,t) := (xs[i]?.getD (fun s => (negativeConstant,s))) s
  (assertion l t).2

def cursor (xs : Program) (i : Nat) := (requireAll (xs.take i) start).2

private theorem append_one (ys : Program) (x : Signal Input) (s : Store Input) :
    (requireAll (ys ++ [x]) s).2 =
      (let (l,t) := x (requireAll ys s).2; (assertion l t).2) := by
  induction ys generalizing s with
  | nil => rfl
  | cons a as ih =>
    exact ih (assertion (a s).1 (a s).2).2

theorem cursor_succ {xs : Program} {i : Nat} (hi : i < xs.length) :
    cursor xs (i+1) = advance xs i (cursor xs i) := by
  unfold cursor advance
  rw [List.take_succ_eq_append_getElem hi,List.getElem?_eq_getElem hi,append_one]
  rfl

def Snapshot (xs : Program) (i next : Nat) (names : Input → Option Nat) (blocks : BlocksCNF) : Prop :=
  cursor xs i = ⟨next,names,blocks.flatten⟩

theorem initial_snapshot (xs : Program) :
    Snapshot xs 0 1 (fun _ => none) [[[positiveConstant]]] := by
  unfold Snapshot cursor
  rw [List.take_zero]
  rfl

theorem next_snapshot {xs : Program} {i next after : Nat} {names names' blocks fresh}
    (old : Snapshot xs i next names blocks) (hi : i < xs.length)
    (step : ∀ tail, advance xs i ⟨next,names,tail⟩ = ⟨after,names',fresh ++ tail⟩) :
    Snapshot xs (i+1) after names' (fresh :: blocks) := by
  unfold Snapshot at *
  rw [cursor_succ hi,old,step]
  rfl

def atBlock (blocks : BlocksCNF) (index : Nat × Nat) : Option (CNF.Clause Nat) :=
  blocks[index.1]?.bind fun cs => cs[index.2]?

def checkBlocks (blocks : BlocksCNF) : List (Nat × Nat) → CNF Nat → Bool
  | [], [] => true
  | pos :: rest, c :: cs => decide (atBlock blocks pos = some c) && checkBlocks blocks rest cs
  | _, _ => false

theorem checkBlocks_sound {blocks positions cs}
    (check : checkBlocks blocks positions cs = true) :
    ∀ c ∈ cs, c ∈ blocks.flatten := by
  induction cs generalizing positions with
  | nil => simp
  | cons c cs ih =>
    cases positions with
    | nil => contradiction
    | cons pos rest =>
      simp only [checkBlocks,Bool.and_eq_true,decide_eq_true_eq] at check
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · have hc := check.1
        unfold atBlock at hc
        cases he : blocks[pos.1]? with
        | none => simp [he] at hc
        | some b =>
          rw [he] at hc
          change b[pos.2]? = some d at hc
          exact List.mem_flatten.mpr ⟨b,List.mem_of_getElem? he,List.mem_of_getElem? hc⟩
      · exact ih check.2 _ hd

theorem snapshot_unsat {xs : Program} {i next names blocks positions}
    {f : Order17Replay.FormulaTree}
    (last : Snapshot xs i next names blocks) (size : xs.length = i)
    (empty : f.proof []) (check : checkBlocks blocks positions f.support.cnf = true) :
    (compile xs).Unsat := by
  unfold Snapshot cursor at last
  rw [←size,List.take_length] at last
  apply Order17Replay.FormulaTree.transfer empty
  intro c hc
  rw [compile,last,List.mem_reverse]
  exact checkBlocks_sound check c hc

#print axioms snapshot_unsat

end DegreeFiveOClique.Census
