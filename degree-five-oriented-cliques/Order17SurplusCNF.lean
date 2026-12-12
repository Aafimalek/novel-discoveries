import Order17AnchorRepeats
import Order17HistogramGate
import Order17Tight

open CaseCNF.RawCircuit
open Finset

namespace DegreeFiveOClique.Census

def surplusTests : List TestIndex :=
  [false,true].flatMap fun incoming => (List.finRange 17).flatMap fun v =>
    ([1,2,3,4].map fun k => (true,incoming,v,k)) ++
    ([2,3,4].map fun k => (false,incoming,v,k))

def surplusAt (o : BaseOps α) (d : Tests α) (s : Nat) (row : CaseRow) (cap : ℤ) (v : Fin 17) :=
  let prod := productive o d v
  let low := 6 + anchorRepeats s row v
  [o.atLeast low.toNat prod, o.atMost (low+cap).toNat prod]

def surplusExtra (o : BaseOps α) (d : Tests α) (s : Nat) (row : CaseRow) (z : SearchBranch)
    (total : Bool) :=
  let cap := residual s row z.flags
  [o.exactly (z.flags-rowFlags row).toNat (List.ofFn o.flag),histogramGate o d z.allowed] ++
  nonanchor.flatMap (surplusAt o d s row cap) ++
  (nonanchorPairs.map fun (u,v) => o.atMost (1+cap).toNat (routeBits o u v)) ++
  (if total then [o.exactly cap.toNat (repeatList o cap.toNat)] else [])

theorem surplusExtra_rel (B s row z total) : List.Forall₂ (Agrees B)
    (surplusExtra rawOps rawTests s row z total)
    (surplusExtra (graphOps B) (degreeTest B) s row z total) := by
  unfold surplusExtra
  refine append_rel (append_rel (append_rel ?_ ?_) ?_) ?_
  · relateBaseOps
    exact histogramGate_rel _ _
  · apply flat_rel
    intro v
    unfold surplusAt
    relateBaseOps <;> exact productive_rel B v
  · apply map_rel
    rintro ⟨u,v⟩
    apply le_rel
    exact routeBits_rel B u v
  · cases total
    · exact .nil
    · exact .cons (exact_rel _ (repeatList_rel _ _)) .nil

theorem surplusExtra_true {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) {z : SearchBranch}
    (hf : z.flags = rowFlags row + exteriorFlags B) (hc : graphHistogram B ∈ z.allowed)
    (total : Bool) : ∀ x ∈ surplusExtra (graphOps B) (degreeTest B) s row z total, x = true := by
  obtain ⟨he,hr,hn,_⟩ := residual_exact h hs p hd
  intro x hx
  simp only [surplusExtra,hf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · subst x
    have flags : ((List.ofFn (graphOps B).flag).countP id : ℤ) = exteriorFlags B := flag_count _
    change decide (_ = _) = true
    rw [decide_eq_true_eq]
    omega
  · subst x; exact histogramGate_true hc
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    have hv0 : v ≠ 0 := by simpa [nonanchor] using hv
    have hp := (productivity_bounds h hs p hd hv0).2
    simp only [surplusAt,productive_eq,anchorRepeats_exact h hs p hv0,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> change decide (_ ≤ _) = true <;>
      rw [decide_eq_true_eq] <;> omega
  · obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp hx
    have hp := pair_bound h hm
    rw [←he] at hp
    change decide ((routeBits (graphOps B) u v).countP id ≤ _) = true
    rw [decide_eq_true_eq]
    omega
  · cases total
    · contradiction
    · rw [List.mem_singleton.mp hx]
      change decide (_ = _) = true
      rw [decide_eq_true_eq]
      apply repeatList_count h
      rw [Int.toNat_of_nonneg hn,he]

def surplusProgram (s : Nat) (row : CaseRow) (z : SearchBranch) :=
  tight rawOps s row true ++ surplusTests.map defineTest ++ surplusExtra rawOps rawTests s row z true

def surplusCNF (s : Nat) (row : CaseRow) (z : SearchBranch) := compile (surplusProgram s row z)

/-- Both pilot and final searches use the full surplus generator. -/
theorem surplusCNF_sat {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) {z : SearchBranch}
    (hf : z.flags = rowFlags row + exteriorFlags B) (hc : graphHistogram B ∈ z.allowed) :
    ∃ a, (surplusCNF s row z).Sat a := by
  have hdr := map_rel (xs := surplusTests) defineTest (fun _ => true) (defineTest_rel h)
  apply compile_sat (append_rel (append_rel (tight_rel B s row true) hdr) (surplusExtra_rel B s row z true))
  intro x hx
  simp only [List.mem_append,List.mem_map] at hx
  rcases hx with ((hx | ⟨_,_,rfl⟩) | hx)
  · exact tight_true h hs p hd _ hx
  · rfl
  · exact surplusExtra_true h hs p hd hf hc true _ hx

#print axioms surplusCNF_sat

end DegreeFiveOClique.Census
