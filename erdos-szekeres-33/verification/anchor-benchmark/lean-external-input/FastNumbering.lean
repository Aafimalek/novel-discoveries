import NumberedCNF
import Std.Data.HashMap.Lemmas

namespace ES33.ExternalInput

open ES33.Numbering Std

private def insertAt {V : Type} [BEq V] [Hashable V] (key : V)
    (state : Nat × HashMap V Nat) : Nat × HashMap V Nat :=
  (state.1 - 1, state.2.insert key state.1)

private theorem foldIndex_counter {V : Type} [BEq V] [Hashable V]
    (keys : List V) (base : Nat) :
    (keys.foldr insertAt (keys.length + base, (∅ : HashMap V Nat))).1 = base := by
  induction keys generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, List.length_cons,
      show xs.length + 1 + base = xs.length + (base + 1) by omega]
    change (xs.foldr insertAt (xs.length + (base + 1), (∅ : HashMap V Nat))).1 - 1 = base
    rw [ih]
    exact Nat.add_sub_cancel base 1

private theorem foldIndex_lookup {V : Type} [BEq V] [LawfulBEq V] [Hashable V]
    (keys : List V) (base : Nat) (v : V) :
    ((keys.foldr insertAt (keys.length + base, (∅ : HashMap V Nat))).2[v]?).getD
      (keys.length + base + 1) = keys.idxOf v + base + 1 := by
  induction keys generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, List.length_cons,
      show xs.length + 1 + base = xs.length + (base + 1) by omega]
    change (((xs.foldr insertAt _).2.insert x (xs.foldr insertAt _).1)[v]?).getD _ = _
    rw [HashMap.getElem?_insert, foldIndex_counter, List.idxOf_cons]
    split
    · simp
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (base + 1)

/-- Construct one cache for the full source dictionary. Right-to-left
insertion preserves first occurrences, even for dictionaries with duplicates. -/
def fastEncode {V : Type} [BEq V] [Hashable V]
    (keys : List V) (formula : CNF V) : NumberedCNF :=
  let count := keys.length
  let cache := (keys.foldr insertAt (count, (∅ : HashMap V Nat))).2
  encode (fun v => cache[v]?.getD (count + 1)) formula

theorem fastEncode_eq_encode {V : Type} [BEq V] [LawfulBEq V] [Hashable V]
    (keys : List V) (formula : CNF V) :
    fastEncode keys formula = encode (fun v => keys.idxOf v + 1) formula := by
  change encode (fun v => ((keys.foldr insertAt (keys.length, (∅ : HashMap V Nat))).2[v]?).getD
    (keys.length + 1)) formula = _
  have heq (v : V) : ((keys.foldr insertAt (keys.length, (∅ : HashMap V Nat))).2[v]?).getD
      (keys.length + 1) = keys.idxOf v + 1 := by
    simpa using foldIndex_lookup keys 0 v
  rw [funext heq]

private theorem compile_eq_encode {V : Type} [BEq V] (keys : List V) (F : CNF V)
    (supports : Supports keys F) :
    compile keys F supports = encode (fun v => keys.idxOf v + 1) F := by
  unfold compile encode scope
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans
    (List.attach_map_val (l := F) (f := fun row => row.map (signed (fun v => keys.idxOf v + 1))))
  intro row _
  change (scopeClause keys row.val (supports row.val row.property)).map (signed (index keys)) = _
  unfold scopeClause
  rw [List.map_map]
  exact List.attach_map_val (l := row.val) (f := signed (fun v => keys.idxOf v + 1))

theorem fastEncode_eq_compile {V : Type} [BEq V] [LawfulBEq V] [Hashable V]
    (keys : List V) (formula : CNF V) (supports : Supports keys formula) :
    fastEncode keys formula = compile keys formula supports :=
  (fastEncode_eq_encode keys formula).trans (compile_eq_encode keys formula supports).symm

#print axioms fastEncode_eq_compile

end ES33.ExternalInput
