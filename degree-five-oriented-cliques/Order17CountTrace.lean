import Order17TreeSupport

open CaseCNF CaseCNF.RawCircuit Std.Sat

namespace DegreeFiveOClique.Census

/-- Split the large final equality at operand boundaries. A chunk carries
all the counter levels as well as the entire compiler state. -/
def CountSnapshot (xs : Program) (i k : Nat) (bits : Program) (p : Nat)
    (levels : Counts) (next : Nat) (names : Input → Option Nat) (blocks : BlocksCNF) : Prop :=
  countAll k blank (bits.take p) (cursor xs i) = (levels, ⟨next,names,blocks.flatten⟩)

private theorem count_append (k : Nat) (a b : Program) (c : Counts) (s : Store Input) :
    countAll k c (a ++ b) s =
      (let (levels, st) := countAll k c a s; countAll k levels b st) := by
  induction a generalizing c s with
  | nil => rfl
  | cons x xs ih =>
    exact ih (fill c (x s).1 (k+1) (x s).2).1 (fill c (x s).1 (k+1) (x s).2).2

theorem begin_count {xs i next names blocks} (k : Nat) (bits : Program)
    (start : Snapshot xs i next names blocks) :
    CountSnapshot xs i k bits 0 blank next names blocks := by
  unfold CountSnapshot
  rw [start,List.take_zero]
  rfl

theorem more_count {xs i k bits p levels next names blocks} {q : Nat} {levels' after fresh}
    (before : CountSnapshot xs i k bits p levels next names blocks)
    (advanceChunk : countAll k levels ((bits.drop p).take q) ⟨next,names,blocks.flatten⟩ =
      (levels', ⟨after,names,fresh ++ blocks.flatten⟩)) :
    CountSnapshot xs i k bits (p+q) levels' after names (fresh :: blocks) := by
  unfold CountSnapshot at *
  rw [List.take_add,count_append,before]
  exact advanceChunk

def finishEq (k : Nat) (levels : Counts) (s : Store Input) : Store Input :=
  let (l,t) := andLits [levels k,(levels (k+1)).negate] s
  (assertion l t).2

theorem end_count {xs : Program} {i k bits p levels next names blocks after fresh}
    (hi : i < xs.length)
    (op : xs[i]? = some (pb .eq k bits))
    (size : bits.length = p)
    (done : CountSnapshot xs i k bits p levels next names blocks)
    (finish : finishEq k levels ⟨next,names,blocks.flatten⟩ =
      ⟨after,names,fresh ++ blocks.flatten⟩) :
    Snapshot xs (i+1) after names (fresh :: blocks) := by
  unfold CountSnapshot at done
  rw [←size,List.take_length] at done
  unfold Snapshot
  rw [cursor_succ hi,advance,op]
  change finishEq k (countAll k blank bits (cursor xs i)).1
    (countAll k blank bits (cursor xs i)).2 = _
  rw [done]
  exact finish

def weightOperands : Program :=
  nonanchorPairs.flatMap fun (u,v) => weightedPair rawOps rawTests rawExtra u v

#print axioms begin_count
#print axioms more_count
#print axioms end_count

end DegreeFiveOClique.Census
