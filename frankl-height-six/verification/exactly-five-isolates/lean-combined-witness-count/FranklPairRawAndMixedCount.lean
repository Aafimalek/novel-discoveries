import FranklPairBlockOpenExtras
import FranklRawPairHoleFinite

/- Static draft, not compiled. -/
namespace FranklForcingFiber
variable {α : Type*} [DecidableEq α]

/-- Simultaneously count ordinary block/source witnesses, proper pair
maxima with an isolate deletion, and one-star mixed omissions. Finiteness
and disjointness of the extra index images are proved, not assumed. -/
theorem leaf_pair_count_with_blocks_raw_and_mixed {G : Finset (Finset α)} {p q : α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hp : p ∈ sources G) (hq : q ∈ sources G) (hpq : p ≠ q)
    (K : Finset (Finset α × Finset α)) (L : Finset (α × Finset α))
    (hK : ∀ z ∈ K, RawPairHole G z.1 z.2 ∧
      p ∉ omittedStars G z.1 ∧ q ∉ omittedStars G z.1)
    (hL : ∀ z ∈ L, z.1 ∈ sources G ∧ z.1 ≠ p ∧ z.1 ≠ q ∧
      z.2 ⊆ isolated G ∧ z.2.Nonempty ∧ mixedStarOmission G z.1 z.2 ∈ G) :
    (ground G).card + (sources G).card + (FranklBlockIncidence.away (starBlocks G) p q).card +
        K.card + L.card ≤ (avoidBoth G (starLeaf G p) (starLeaf G q)).card + 1 := by
  classical
  let T := rawPairHoleWitnesses K
  let f : α × Finset α → Finset α := fun z => mixedStarOmission G z.1 z.2
  let M := L.image f
  let E := T ∪ M
  have hKR : ∀ z ∈ K, RawPairHole G z.1 z.2 := fun z hz => (hK z hz).1
  have hLR : ∀ z ∈ L, z.1 ∈ sources G ∧ z.2 ⊆ isolated G := by
    intro z hz
    obtain ⟨hr,_,_,hJ,_,_⟩ := hL z hz
    exact ⟨hr,hJ⟩
  have hT : T.card = K.card := rawPairHoleWitnesses_card hG hm K hKR
  have hf : Set.InjOn f (↑L : Set (α × Finset α)) := by
    intro a ha b hb he
    obtain ⟨haS,haI⟩ := hLR a ha
    obtain ⟨hbS,hbI⟩ := hLR b hb
    change mixedStarOmission G a.1 a.2 = mixedStarOmission G b.1 b.2 at he
    have hab : a.1 = b.1 := by
      by_contra hn
      exact mixedStarOmission_ne_of_sources_ne hG hm haS hbS hn hbI he
    apply Prod.ext hab
    exact mixedStarOmission_hole_injective haS haI hbI (hab.symm ▸ he)
  have hM : M.card = L.card := Finset.card_image_of_injOn hf
  have hTM : Disjoint T M := rawPairHoleWitnesses_disjoint_mixed hG hm K hKR L hLR
  have hTMc : E.card = K.card + L.card := by
    change (T ∪ M).card = K.card + L.card
    rw [Finset.card_union_of_disjoint hTM,hT,hM]
  have hEX : Disjoint E ((sources G).image (sourceWitnessTop G hG hm)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hAX
    rcases Finset.mem_union.mp hA with hAT | hAM
    · exact (Finset.disjoint_left.mp (rawPairHoleWitnesses_disjoint_sourceTops hG hm K hKR)) hAT hAX
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hAM
      obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hAX
      exact mixedStarOmission_ne_sourceWitnessTop hG hm (hLR z hz).1 hr z.2 he.symm
  have hEY : Disjoint E (starPairMaxima G) := by
    apply Finset.disjoint_left.mpr
    intro A hA hAY
    rcases Finset.mem_union.mp hA with hAT | hAM
    · exact (Finset.disjoint_left.mp (rawPairHoleWitnesses_disjoint_pairMaxima hG hm K hKR)) hAT hAY
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hAM
      exact mixedStarOmission_notMem_pairMaxima hG hm (hLR z hz).1 (hLR z hz).2 hAY
  have hE : ∀ ⦃A⦄, A ∈ E → A ∈ G ∧ starLeaf G p ∈ A ∧ starLeaf G q ∈ A ∧
      A ≠ ground G ∧ ∀ v ∈ ground G, A ≠ avoid G v := by
    intro A hA
    rcases Finset.mem_union.mp hA with hAT | hAM
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hAT
      obtain ⟨hR,hpN,hqN⟩ := hK z hz
      exact rawPairHole_noncanonical_containing hG hm hR hp hq hpN hqN
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hAM
      obtain ⟨hr,hrp,hrq,hI,hn,hzG⟩ := hL z hz
      exact ⟨hzG,chosen_leaf_mem_mixedOther hG hm hr hp hrp hI,
        chosen_leaf_mem_mixedOther hG hm hr hq hrq hI,
        mixedStarOmission_ne_ground hr z.2,fun _ _ => mixedStarOmission_ne_avoid hr hI hn⟩
  have hlo := leaf_pair_count_with_blocks_and_extras hG hm hp hq hpq hE hEX hEY
  rw [hTMc] at hlo
  omega

#print axioms leaf_pair_count_with_blocks_raw_and_mixed
end FranklForcingFiber
