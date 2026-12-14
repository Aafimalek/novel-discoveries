import Order17TraceCommands

open CaseCNF.RawCircuit Std.Sat

namespace DegreeFiveOClique.Census
open Order17Replay

/-- Split the balanced RUP context into subtrees. At a leaf the two
projections coincide, so even a bad proposed split cannot lose clauses. -/
def premiseHalf (left : Bool) : FormulaTree → FormulaTree
  | .and l r => if left then l else r
  | f => f

def Occurs (blocks : BlocksCNF) (f : FormulaTree) : Prop :=
  ∀ c ∈ f.support.cnf, c ∈ blocks.flatten

theorem occurs_node {blocks : BlocksCNF} {f : FormulaTree}
    (hl : Occurs blocks (premiseHalf true f))
    (hr : Occurs blocks (premiseHalf false f)) : Occurs blocks f := by
  cases f with
  | one | source => exact hl
  | and l r =>
    intro c hc
    exact (List.mem_append.mp hc).elim (hl c) (hr c)

theorem occurs_part {blocks positions} {f : FormulaTree}
    (checked : checkBlocks blocks positions f.support.cnf = true) :
    Occurs blocks f := checkBlocks_sound checked

theorem snapshot_tree_unsat {xs : Program} {i next names blocks}
    {f : FormulaTree} (last : Snapshot xs i next names blocks)
    (size : xs.length = i) (empty : f.proof []) (allPremises : Occurs blocks f) :
    (compile xs).Unsat := by
  unfold Snapshot cursor at last
  rw [←size,List.take_length] at last
  apply FormulaTree.transfer empty
  intro c hc
  rw [compile,last,List.mem_reverse]
  exact allPremises c hc

#print axioms occurs_node
#print axioms snapshot_tree_unsat

end DegreeFiveOClique.Census
