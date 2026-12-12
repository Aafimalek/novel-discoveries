import Order17CubeRelabel
import Order17SurplusCNF
import Order17WeightedBits

open CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

def cubePin (o : BaseOps α) (s : Nat) (e : Back) :=
  let u := anchorNeighbor e.1
  let v := outsideLabel e.2
  if u.val ≤ s then o.arc v u else o.arc u v

def weightedTail :=
  extraDefinitions ++ [weightedAssertion rawOps rawTests rawExtra]

def cubePrefix (s : Nat) (row : CaseRow) (z : SearchBranch) (c : Cube) :=
  tight rawOps s row false ++ surplusTests.map defineTest ++
  surplusExtra rawOps rawTests s row z false ++ c.map (cubePin rawOps s)

def cubeProgram (s idx : Nat) (row : CaseRow) (z : SearchBranch) (c : Cube) :=
  cubePrefix s row z c ++
    if s = 1 ∧ idx = 16 ∧ z.flags = 1 then weightedTail else []

def cubeCNF (s idx : Nat) (row : CaseRow) (z : SearchBranch) (c : Cube) :=
  compile (cubeProgram s idx row z c)

def Satisfied (B : Fin 17 → Fin 17 → Bool) (xs : List (Signal Input)) :=
  ∃ vs, List.Forall₂ (Agrees B) xs vs ∧ ∀ x ∈ vs, x = true

theorem Satisfied.append {B xs ys} (h : Satisfied B xs) (g : Satisfied B ys) :
    Satisfied B (xs ++ ys) := by
  obtain ⟨vs,hv,ht⟩ := h
  obtain ⟨ws,hw,hs⟩ := g
  exact ⟨_,append_rel hv hw,fun x hx => (List.mem_append.mp hx).elim (ht _) (hs _)⟩

theorem Satisfied.compile {B xs} (h : Satisfied B xs) :
    ∃ a, (CaseCNF.RawCircuit.compile xs).Sat a := by
  obtain ⟨_,hv,ht⟩ := h
  exact compile_sat hv ht

theorem weightTail_true {B row} (h : Oclique B) (p : PinnedRow B 1 row false)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    (hr : (table 1)[16]? = some row) (hf : (1 : ℤ) = rowFlags row + exteriorFlags B) :
    Satisfied B weightedTail := by
  unfold weightedTail extraDefinitions
  apply Satisfied.append
  · refine ⟨nonanchorPairs.flatMap fun _ => (List.range 3).map fun _ => true,?_,?_⟩
    · apply flat_rel
      rintro ⟨u,v⟩
      apply map_rel
      exact defineExtra_rel h u v
    · intro x hx
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
      rfl
  · refine ⟨_,.cons (weighted_rel B) .nil,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact weighted_true h p hd hr hf

theorem cubeCNF_sat {B s row} (h : Oclique B) (p : PinnedRow B s row false)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) (hs : s = 1 ∨ s = 2)
    {idx : Nat} (hr : (table s)[idx]? = some row) {z : SearchBranch}
    (hf : z.flags = rowFlags row + exteriorFlags B) (hc : graphHistogram B ∈ z.allowed)
    {c : Cube} (hp : ∀ e ∈ c, hasBack B s e = true) : ∃ a, (cubeCNF s idx row z c).Sat a := by
  apply Satisfied.compile (B := B)
  unfold cubeProgram cubePrefix
  refine Satisfied.append (Satisfied.append (Satisfied.append (Satisfied.append ?_ ?_) ?_) ?_) ?_
  · exact ⟨_,tight_rel B s row false,tight_true h hs p hd⟩
  · refine ⟨_,map_rel _ (fun _ => true) (defineTest_rel h),?_⟩
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  · exact ⟨_,surplusExtra_rel B s row z false,surplusExtra_true h hs p hd hf hc false⟩
  · refine ⟨c.map (hasBack B s),map_rel _ _ ?_,?_⟩
    · intro e
      by_cases he : (anchorNeighbor e.1).val ≤ s <;>
        simp only [cubePin,hasBack,reverseBit,he,if_true,if_false] <;> exact arc_rel B _ _
    · intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact hp e he
  · split
    · next hw =>
        obtain ⟨rfl,rfl,he⟩ := hw
        exact weightTail_true h p hd hr (he.symm.trans hf)
    · exact ⟨[],.nil,by simp⟩

theorem covered_cube_sat {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    {idx : Nat} {zs : List SearchBranch} {z : SearchBranch} {n : Nat}
    (hr : (table s)[idx]? = some row) (hp : (plans s)[idx]? = some (.split zs))
    (hz : z ∈ zs) (hk : z.kind = .cubes n)
    (hf : z.flags = rowFlags row + exteriorFlags B) (hc : graphHistogram B ∈ z.allowed) :
    ∃ c ∈ archivedCubes s idx, ∃ a, (cubeCNF s idx row z c).Sat a := by
  have cov := (order17_cube_cover h hs p hd hr hp hz hk).2
  obtain ⟨C,c,hm,hC,hdC,pC,ef,eh,hpins⟩ := cov.relabel h hs p hd
  exact ⟨c,hm,cubeCNF_sat hC pC hdC hs hr (by rw [ef]; exact hf) (by rw [eh]; exact hc) hpins⟩

#print axioms covered_cube_sat

end DegreeFiveOClique.Census
