import Order17CubePaths

namespace DegreeFiveOClique.Census

abbrev GoalPair := Fin 4 × Fin 4
abbrev Cube := List Back
abbrev Moves := List (Fin 12 × Fin 12)
abbrev CubeWitness := Nat × Moves

def goodGoal (s : Nat) (ij : GoalPair) : Bool :=
  decide (ij.1 ≠ ij.2 ∧ ((anchorNeighbor ij.1).val ≤ s ↔ (anchorNeighbor ij.2).val ≤ s))

def selectPaths (row : CaseRow) : List GoalPair → List Cube
  | [] => [[]]
  | g :: goals => (pathChoices row g).flatMap fun e => (selectPaths row goals).map (e :: ·)

def feasible (row : CaseRow) (c : Cube) : Bool :=
  c.all fun e => c.all fun f => compatible row e f

def candidatesForCubes (row : CaseRow) (goals : List GoalPair) :=
  (selectPaths row goals).filter (feasible row)

def permuteColumns : Moves → Equiv.Perm (Fin 12)
  | [] => Equiv.refl _
  | (x,y) :: rest => (Equiv.swap x y).trans (permuteColumns rest)

def preserves (row : CaseRow) (moves : Moves) : Bool :=
  moves.all fun (x,y) => maskAt row x == maskAt row y

def checkWitness (row : CaseRow) (cubes : List Cube) (es : Cube) (w : CubeWitness) : Bool :=
  match cubes[w.1]? with
  | none => false
  | some c => preserves row w.2 &&
      c.all fun e => decide ((e.1,permuteColumns w.2 e.2) ∈ es)

def checkAll (row : CaseRow) (cubes : List Cube) : List Cube → List CubeWitness → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkWitness row cubes c w && checkAll row cubes cs ws
  | _, _ => false

def checkCubes (s : Nat) (row : CaseRow) (goals : List GoalPair) (cubes : List Cube)
    (ws : List CubeWitness) : Bool :=
  row.edges.isEmpty && goals.all (goodGoal s) &&
    checkAll row cubes (candidatesForCubes row goals) ws

theorem preserves_sound {row moves} (h : preserves row moves = true) (j) :
    maskAt row (permuteColumns moves j) = maskAt row j := by
  induction moves generalizing j with
  | nil => rfl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    simp only [preserves,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    change maskAt row (permuteColumns xs (Equiv.swap x y j)) = _
    rw [ih h.2]
    by_cases hx : j = x
    · subst j; simpa using h.1.symm
    by_cases hy : j = y
    · subst j; simpa using h.1
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem selectPaths_exists {B s row} (h : Oclique B) (p : PinnedRow B s row)
    (he : row.edges = []) {goals : List GoalPair} (hg : goals.all (goodGoal s) = true) :
    ∃ es ∈ selectPaths row goals, ∀ e ∈ es, hasBack B s e = true := by
  induction goals with
  | nil => exact ⟨[],by simp [selectPaths],by simp⟩
  | cons g gs ih =>
    obtain ⟨i,j⟩ := g
    simp only [List.all_cons,Bool.and_eq_true] at hg
    have ok := of_decide_eq_true hg.1
    obtain ⟨e,hm,hb⟩ := path_exists h p he (i := i) (j := j) ok.1 ok.2
    obtain ⟨es,hs,ht⟩ := ih hg.2
    refine ⟨e :: es,List.mem_flatMap.mpr ⟨e,hm,List.mem_map.mpr ⟨es,hs,rfl⟩⟩,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hb
    · exact ht _ hf

theorem checkAll_sound {row cubes cs ws} (h : checkAll row cubes cs ws = true)
    {c} (hm : c ∈ cs) : ∃ w, checkWitness row cubes c w = true := by
  induction cs generalizing ws with
  | nil => contradiction
  | cons d ds ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [checkAll,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨w,h.1⟩
      · exact ih h.2 hm

def Covered (B : Fin 17 → Fin 17 → Bool) (s : Nat) (row : CaseRow) (cubes : List Cube) : Prop :=
  ∃ (J : Equiv.Perm (Fin 12)) (c : Cube), c ∈ cubes ∧
    (∀ j, maskAt row (J j) = maskAt row j) ∧
    ∀ e ∈ c, hasBack B s (e.1,J e.2) = true

theorem checkCubes_sound {B s row} (h : Oclique B) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) {goals cubes ws}
    (ok : checkCubes s row goals cubes ws = true) : Covered B s row cubes := by
  simp only [checkCubes,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨es,hmem,ht⟩ := selectPaths_exists h p ok.1.1 ok.1.2
  have hc : es ∈ candidatesForCubes row goals := by
    apply List.mem_filter.mpr
    exact ⟨hmem,List.all_eq_true.mpr fun e he => List.all_eq_true.mpr fun f hf =>
      back_compatible p hd (ht e he) (ht f hf)⟩
  obtain ⟨w,hw⟩ := checkAll_sound ok.2 hc
  unfold checkWitness at hw
  split at hw
  · contradiction
  next c he =>
    obtain ⟨hp,himg⟩ := Bool.and_eq_true_iff.mp hw
    exact ⟨permuteColumns w.2,c,List.mem_of_getElem? he,preserves_sound hp,
      fun e hm => ht _ (of_decide_eq_true (List.all_eq_true.mp himg e hm))⟩

#print axioms checkCubes_sound

end DegreeFiveOClique.Census
