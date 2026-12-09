import Schedule
import Deletion

namespace Golomb.AW

/-- Each traversed gap and its predecessor together span at least T. -/
def spacedFrom (T : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | p, x::xs => T≤p+x ∧ spacedFrom T x xs

private theorem parts (T p : Nat) (xs ys : List Nat) :
    spacedFrom T p (xs++ys) ↔ spacedFrom T p xs ∧ spacedFrom T (xs.getLast?.getD p) ys := by
  induction xs generalizing p with
  | nil => simp [spacedFrom]
  | cons a xs ih => simp [spacedFrom,ih,List.getLast?_cons, and_assoc]

private theorem anyStart {T p : Nat} {xs : List Nat} (h : spacedFrom T p xs) :
    spacedFrom T T xs := by cases xs <;> simp_all [spacedFrom]

private theorem rotateSpaced (T p : Nat) (xs ys : List Nat)
    (closed : spacedFrom T ((xs++ys).getLast?.getD p) (xs++ys)) :
    spacedFrom T T (ys++xs) := by
  obtain ⟨left,right⟩ := (parts ..).mp closed
  cases ys with
  | nil => simpa using anyStart left
  | cons y ys =>
    apply (parts ..).mpr
    exact ⟨anyStart right, by simpa [List.getLast?_cons] using left⟩

private theorem blockLast (c G s n : Nat) :
    (blocks c G s (n+1)).getLast?=some (c+(n+1)) := by simp [blocks]

private theorem blocksSpaced (T p c G s n : Nat) (ok : n≤s)
    (entry : T≤p+G) (small : T≤G+(s-n)) (large : T≤G+c+1) :
    spacedFrom T p (blocks c G s n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [blocks,parts]
    refine ⟨ih (by omega) (by omega),?_⟩
    cases n with
    | zero => simp [blocks,spacedFrom]; omega
    | succ n => simp [blockLast,spacedFrom]; omega

private theorem oddSpaced (p c a : Nat) (prev : c≤p) (ok : a≤c) :
    spacedFrom (2*c) p (oddRows c a) := by
  induction a generalizing p with
  | zero => simp [oddRows,spacedFrom]; omega
  | succ a ih =>
    rw [oddRows,parts,parts]
    refine ⟨⟨by simp [spacedFrom]; omega,?_⟩,?_⟩
    · simp only [List.getLast?_singleton,Option.getD_some]
      apply blocksSpaced <;> omega
    · apply ih _ _ (by omega)
      simp [List.getLast?_cons, blockLast]

private theorem evenSpaced (p c a : Nat) (prev : c≤p) (ok : a≤c+1) :
    spacedFrom (2*c+1) p (evenRows c a) := by
  induction a generalizing p with
  | zero => trivial
  | succ a ih =>
    rw [evenRows,parts,parts]
    refine ⟨⟨blocksSpaced _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),?_⟩,?_⟩
    · cases a with
      | zero => simp [blocks,spacedFrom]; omega
      | succ a => simp [blockLast,spacedFrom]; omega
    · apply ih _ _ (by omega)
      simp

private theorem evenLast (p c a : Nat) (hp : c≤p) :
    c≤(evenRows c a).getLast?.getD p := by
  induction a generalizing p with
  | zero => simpa [evenRows]
  | succ a ih =>
    have := ih (c+(a+1)) (by omega)
    rw [evenRows, List.getLast?_append, List.getLast?_append]
    cases e : (evenRows c a).getLast? with
    | none => simp
    | some v => simp [e] at this ⊢; omega

private theorem oddLast (c a : Nat) : (oddRows c a).getLast?=some c := by
  induction a with
  | zero => rfl
  | succ a ih => simp [oddRows, List.getLast?_cons, List.getLast?_append, ih]

private theorem repeatSpaced (T p k t : Nat) (first : T≤p+k) (next : T≤k+k) :
    spacedFrom T p (List.replicate t k) := by
  induction t generalizing p with
  | zero => trivial
  | succ t ih => simpa [List.replicate_succ,spacedFrom,first] using ih k next

/-- The literal rotated prefix has uniformly separated consecutive gap pairs. -/
theorem cutSpacing (even : Bool) (h t : Nat) (height : 1≤h) (tail : 0<t) :
    spacedFrom (cutoff even h+1) (cutoff even h+1) (cutWord even h t) := by
  let k := cutoff even h
  let word := prefixWord even h t
  have closed : spacedFrom (k+1) k word := by
    cases even with
    | false =>
      simp only [k,word,prefixWord,cutoff,Bool.false_eq_true,ite_false,Nat.add_zero]
      apply (parts ..).mpr
      constructor
      · have e : 2*h+1+1=2*(h+1) := by omega
        rw [e]; exact oddSpaced (2*h+1) (h+1) (h-1) (by omega) (by omega)
      · rw [oddLast]; simp only [Option.getD_some]; apply repeatSpaced <;> omega
    | true =>
      simp only [k,word,prefixWord,cutoff,ite_true]
      apply (parts ..).mpr
      constructor
      · have e : 2*h+1+1+1=2*(h+1)+1 := by omega
        rw [e]; exact evenSpaced (2*h+1+1) (h+1) h (by omega) (by omega)
      · have := evenLast (2*h+1+1) (h+1) h (by omega)
        apply repeatSpaced <;> omega
  have last : word.getLast?=some k := by
    cases t with
    | zero => omega
    | succ t => simp [word,k,prefixWord,List.getLast?_replicate]
  let i := if 2≤t then word.length-1 else if even then 0 else 2*(k-3)
  apply rotateSpaced (k+1) k (word.take i) (word.drop i)
  rw [List.take_append_drop,last]
  exact closed

#print axioms cutSpacing
private theorem holeCons (a : Bool) (w : List Bool) :
    holes (a::w) = (if a then [] else [0]) ++ (holes w).map Nat.succ := by
  simp only [holes,List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map,
    Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ]
  cases a <;> simp

private theorem beforeMarks (n : Nat) (w : List Bool) :
    holes (List.replicate n true ++ w)=(holes w).map (n+·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,holeCons,ih,List.map_map,Function.comp_def,
      Nat.succ_add,Nat.add_assoc]

def positions (p : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | n::a::xs => (p+n) :: positions (p+n+1) (a::xs)

theorem holePositions (ns : List Nat) (p : Nat) :
    (holes (materialize ns)).map (p+·) = positions p ns := by
  induction ns generalizing p with
  | nil => simp [materialize,holes,positions]
  | cons n xs ih =>
    cases xs with
    | nil =>
      have h := beforeMarks n []
      simpa [materialize,positions,holes] using congrArg (List.map (p+·)) h
    | cons a xs =>
      simp only [materialize,beforeMarks,holeCons,Bool.false_eq_true,ite_false,
        List.singleton_append,List.map_cons,List.map_map,Function.comp_def,
        Nat.add_zero,positions]
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        congrArg (List.cons (p+n)) (ih (p+n+1))

private theorem positionSpacing (ns : List Nat) (p prev T : Nat)
    (gap : spacedFrom T prev (ns.map Nat.succ)) (i : Nat)
    (hi : i+2<(positions p ns).length) :
    (positions p ns)[i]+T≤(positions p ns)[i+2] := by
  induction ns generalizing p prev i with
  | nil => simp [positions] at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp [positions] at hi
    | cons b rest =>
      have g := gap.2
      cases i with
      | succ i =>
        exact ih (p+a+1) (a+1) g i (by simp [positions] at hi; omega)
      | zero =>
        cases rest with
        | nil => simp [positions] at hi
        | cons c rest =>
          cases rest with
          | nil => simp [positions] at hi
          | cons e rest =>
            have bound := g.2.1
            simp [positions]; omega

theorem literalHoleSpacing (even : Bool) (h t : Nat) (height : 1≤h) (tail : 0<t) :
    let H := holes (witnessWord even h t)
    ∀ i (hi : i+2<H.length), H[i]+(cutoff even h+1)≤H[i+2] := by
  intro H i hi
  let runs := runLengths even h t
  have hp : H=positions 0 runs := by
    simpa [H,runs,witnessWord] using holePositions (runLengths even h t) 0
  have undo (xs : List Nat) (pos : ∀ x∈xs, 1≤x) : (xs.map (·-1)).map Nat.succ = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := pos a (by simp)
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by omega, ih (fun x hx => pos x (by simp [hx]))⟩
  have lifted : runs.map Nat.succ=cutWord even h t := by
    apply undo
    intro x hx
    have c := List.count_pos_iff.mpr hx
    rw [cutInventory _ _ _ _ height] at c
    have k : 2≤cutoff even h := by unfold cutoff; omega
    split at c <;> split at c <;> omega
  have g := cutSpacing even h t height tail
  rw [← lifted] at g
  have bound := positionSpacing runs 0 _ _ g i (by simpa [← hp] using hi)
  simpa only [hp] using bound

#print axioms literalHoleSpacing

private theorem positionsLength (p : Nat) (ns : List Nat) :
    (positions p ns).length = ns.length-1 := by
  induction ns generalizing p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest => simp [positions, ih]

/-- The literal witness has exactly one hole between consecutive runs. -/
theorem literalHoleCount (even : Bool) (h t : Nat) :
    (holes (witnessWord even h t)).length = (runLengths even h t).length-1 := by
  have e := congrArg List.length (holePositions (runLengths even h t) 0)
  simp only [List.length_map] at e
  rw [witnessWord, e, positionsLength]

#print axioms literalHoleCount
end Golomb.AW
