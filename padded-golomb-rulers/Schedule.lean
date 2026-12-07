import Foundations

namespace Golomb.AW

/-- Complete four-gap blocks, read in increasing within-row index. -/
def blocks (c guard small : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => blocks c guard small n ++ [guard,small-(n+1),guard,c+(n+1)]

def oddRows (c : Nat) : Nat → List Nat
  | 0 => [c]
  | a+1 => [c] ++ blocks c (c+(a+1)) c (a+1) ++ oddRows c a

def evenRows (c : Nat) : Nat → List Nat
  | 0 => []
  | a+1 => let guard := c+(a+1)
           blocks c guard (c+1) a ++ [guard,(c+1)-(a+1),guard] ++ evenRows c a

private theorem blockCounts (c G s n x : Nat) (ok : n≤s) :
    (blocks c G s n).count x =
      (if G=x then 2*n else 0) + (if s-n≤x ∧ x<s then 1 else 0) +
      (if c<x ∧ x≤c+n then 1 else 0) := by
  induction n with
  | zero => simp [blocks]; grind
  | succ n ih =>
    rw [blocks,List.count_append,ih (by omega)]
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    grind

private theorem shiftBlocks (c G s n : Nat) (ok : n≤s) :
    blocks (c+1) (G+1) (s+1) n = (blocks c G s n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : s+1-(n+1)=(s-(n+1))+1 := by omega
    simp [blocks, ih (by omega), hs, Nat.add_comm, Nat.add_left_comm]

private theorem shiftOdd (c a : Nat) (ok : a≤c) :
    oddRows (c+1) a = (oddRows c a).map Nat.succ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [oddRows,List.map_append,List.map_cons,List.map_nil]
    rw [← shiftBlocks c (c+(a+1)) c (a+1) ok, ← ih (by omega)]
    rw [show c+1+(a+1)=c+(a+1)+1 by omega]

private theorem shiftEven (c a : Nat) (ok : a≤c) :
    evenRows (c+1) a = (evenRows c a).map Nat.succ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [evenRows,List.map_append,List.map_cons,List.map_nil]
    rw [← shiftBlocks c (c+(a+1)) (c+1) a (by omega), ← ih (by omega)]
    have e : c+1+(a+1)=c+(a+1)+1 := by omega
    have f : c+1+1-(a+1)=(c+1-(a+1))+1 := by omega
    simp [e,f]

private theorem succCount (xs : List Nat) (x : Nat) :
    (xs.map Nat.succ).count (x+1) = xs.count x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.count_cons,ih]

private theorem zeroCount (xs : List Nat) : (xs.map Nat.succ).count 0 = 0 := by
  apply List.count_eq_zero.mpr; simp

/-- The entire nonterminal portion at odd cutoff 2*n+3. -/
theorem inventoryOdd (n x : Nat) :
    (oddRows (n+2) n).count x = if 2≤x ∧ x≤2*n+2 then x-1 else 0 := by
  induction n generalizing x with
  | zero => simp [oddRows,List.count_cons]; grind
  | succ n ih =>
    rw [oddRows, List.count_append, List.count_append,blockCounts _ _ _ _ _ (by omega)]
    rw [show n+1+2=(n+2)+1 by omega,shiftOdd (n+2) n (by omega)]
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    cases x with
    | zero => rw [zeroCount]; grind
    | succ x => rw [succCount, ih]; grind

/-- The entire nonterminal portion at even cutoff 2*h+2. -/
theorem inventoryEven (h x : Nat) :
    (evenRows (h+1) h).count x = if 2≤x ∧ x≤2*h+1 then x-1 else 0 := by
  induction h generalizing x with
  | zero => simp [evenRows]; omega
  | succ h ih =>
    rw [evenRows, List.count_append, List.count_append,blockCounts _ _ _ _ _ (by omega)]
    rw [shiftEven (h+1) h (by omega)]
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    cases x with
    | zero => rw [zeroCount]; grind
    | succ x => rw [succCount,ih]; grind

#print axioms inventoryOdd
#print axioms inventoryEven
def cutoff (even : Bool) (h : Nat) := 2*h+1+(if even then 1 else 0)

def prefixWord (even : Bool) (h t : Nat) := (if even then evenRows (h+1) h
  else oddRows (h+1) (h-1)) ++ List.replicate t (cutoff even h)

def cutWord (even : Bool) (h t : Nat) :=
  let word := prefixWord even h t
  let cut := if 2≤t then word.length-1 else if even then 0 else 2*(cutoff even h-3)
  word.drop cut ++ word.take cut

/-- Multiplicities for the literal rotated schedule of the paper, including
the shortened terminal block at every intermediate size. -/
theorem cutInventory (even : Bool) (h t x : Nat) (height : 1≤h) :
    (cutWord even h t).count x =
       (if 2≤x ∧ x<cutoff even h then x-1 else 0) +
       (if x=cutoff even h then t else 0) := by
  have rotate (ls : List Nat) (i : Nat) : (ls.drop i ++ ls.take i).count x = ls.count x := by
    rw [List.count_append,Nat.add_comm,← List.count_append,List.take_append_drop]
  unfold cutWord
  rw [rotate]
  cases even with
  | true =>
    simp only [prefixWord,ite_true,List.count_append,inventoryEven,List.count_replicate,beq_iff_eq]
    simp only [cutoff,ite_true]
    grind
  | false =>
    cases h with
    | zero => omega
    | succ n =>
      simp only [prefixWord,Bool.false_eq_true,ite_false,List.count_append,Nat.add_one_sub_one,
        inventoryOdd,List.count_replicate,beq_iff_eq,cutoff]
      grind

/-- Sorted comparison list, expressed using run lengths n = gap length - 1. -/
def cheapRuns : Nat → List Nat
  | 0 => []
  | q+1 => cheapRuns q ++ List.replicate q q

private theorem cheapCounts (q x : Nat) : (cheapRuns q).count x = if x<q then x else 0 := by
  induction q with
  | zero => simp [cheapRuns]
  | succ q ih => simp only [cheapRuns,List.count_append,List.count_replicate,beq_iff_eq,ih]; grind

def runLengths (even : Bool) (h t : Nat) := (cutWord even h t).map (·-1)

theorem runInventory (even : Bool) (h t : Nat) (height : 1≤h) :
    (runLengths even h t).Perm
       (cheapRuns (cutoff even h-1) ++ List.replicate t (cutoff even h-1)) := by
  have gapPos (x : Nat) (hx : x∈cutWord even h t) : 2≤x := by
    have hit := List.count_pos_iff.mpr hx
    rw [cutInventory _ _ _ _ height] at hit
    unfold cutoff at hit
    split at hit <;> grind
  have shift (xs : List Nat) (positive : ∀ z∈xs, 2≤z) (x : Nat) :
      (xs.map (·-1)).count x = xs.count (x+1) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := positive a (by simp)
      have rest := ih (fun z hz => positive z (by simp [hz]))
      simp only [List.map_cons,List.count_cons,rest,beq_iff_eq]; grind
  apply List.perm_iff_count.mpr
  intro x
  rw [runLengths,shift _ gapPos,cutInventory _ _ _ _ height,
      List.count_append,cheapCounts,List.count_replicate]
  have hk : 2≤cutoff even h := by unfold cutoff; omega
  simp only [beq_iff_eq]
  grind

theorem sizeOfRuns (q : Nat) :
    (cheapRuns q).length = Golomb.slots q ∧ (cheapRuns q).sum = Golomb.weight q := by
  induction q with
  | zero => decide
  | succ q ih => simp [cheapRuns, Golomb.slots, Golomb.weight, ih.1, ih.2]

theorem scheduleSizes (even : Bool) (h t : Nat) (height : 1≤h) :
    let q := cutoff even h - 1
    (runLengths even h t).length=Golomb.slots q+t ∧
      (runLengths even h t).sum=Golomb.weight q+q*t := by
  have perm := runInventory even h t height
  have sum := perm.sum_nat
  have length := perm.length_eq
  simp [sizeOfRuns, Nat.mul_comm] at length sum ⊢
  exact ⟨length,sum⟩

#print axioms cutInventory
#print axioms scheduleSizes
/-- Convert run lengths to the original integer interval, retaining the holes
between runs and removing the two exterior sentinel sites. -/
def materialize : List Nat → List Bool
  | [] => []
  | [n] => List.replicate n true
  | n::a::rest => List.replicate n true ++ false :: materialize (a::rest)

theorem materialStats (as : List Nat) (nonempty : as≠[])
    (positive : ∀ x∈as, 0<x) :
    (materialize as).count true=as.sum ∧
    (materialize as).length+1=as.sum+as.length ∧
    (materialize as).head?=some true ∧ (materialize as).getLast?=some true := by
  induction as with
  | nil => contradiction
  | cons a xs ih =>
    have ha : 0<a := positive a (by simp)
    cases xs with
    | nil =>
      cases a with
      | zero => omega
      | succ n => simp [materialize,List.getLast?_replicate,List.head?_replicate]
    | cons b rest =>
      have h := ih (by simp) (fun x hx => positive x (by simp [hx]))
      obtain ⟨count,len,head,last⟩ := h
      cases a with
      | zero => omega
      | succ n =>
        rw [materialize]
        simp only [List.sum_cons,List.length_cons] at len
        simp [List.replicate_succ,count,List.getLast?_cons,last] <;> omega

def witnessWord (even : Bool) (h t : Nat) := materialize (runLengths even h t)

theorem literalWitnessSizes (even : Bool) (h t : Nat) (height : 1≤h) (tail : 0<t) :
    let q := cutoff even h-1
    let w := witnessWord even h t
    let b := Golomb.slots q+t
    w.count true=Golomb.weight q+q*t ∧ w.length+1=w.count true+b ∧
      w.head?=some true ∧ w.getLast?=some true := by
  let ls := runLengths even h t
  have sizes := scheduleSizes even h t height
  have nonempty : ls≠[] := by
    intro empty
    change runLengths even h t=[] at empty
    simp [empty] at sizes; omega
  have positive (x : Nat) (hx : x∈ls) : 0<x := by
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hx
    have n := List.count_pos_iff.mpr mem
    rw [cutInventory _ _ _ _ height] at n
    unfold cutoff at n
    split at n <;> grind
  have stat := materialStats ls nonempty positive
  change (materialize ls).count true=_ ∧ (materialize ls).length+1=(materialize ls).count true+_ ∧ _
  change ls.length=_ ∧ ls.sum=_ at sizes
  exact ⟨by omega,by omega,stat.2.2⟩

#print axioms literalWitnessSizes
end Golomb.AW
