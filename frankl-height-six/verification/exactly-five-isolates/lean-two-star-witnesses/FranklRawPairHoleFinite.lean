import FranklRawPairHoleDistinct

/- Static draft, not compiled. -/
namespace FranklForcingFiber
variable {α : Type*} [DecidableEq α]

def rawPairHoleWitnesses (K : Finset (Finset α × Finset α)) : Finset (Finset α) :=
  K.image (fun z => z.1 \ z.2)

theorem rawPairHoleWitnesses_card {G : Finset (Finset α)}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (K : Finset (Finset α × Finset α))
    (hK : ∀ z ∈ K, RawPairHole G z.1 z.2) :
    (rawPairHoleWitnesses K).card = K.card := by
  unfold rawPairHoleWitnesses
  apply Finset.card_image_of_injOn
  intro z hz w hw he
  obtain ⟨h₁,h₂⟩ := rawPairHole_injective hG hm (hK z hz) (hK w hw) he
  exact Prod.ext h₁ h₂

theorem omittedStars_mixedStarOmission_singleton
    {G : Finset (Finset α)} {r : α} {J : Finset α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hr : r ∈ sources G) (hJ : J ⊆ isolated G) :
    omittedStars G (mixedStarOmission G r J) = {r} := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,hn⟩ := mem_omittedStars.mp h
    by_contra her
    have hxr : x ≠ r := fun e => her (Finset.mem_singleton.mpr e)
    exact hn (chosen_leaf_mem_mixedOther hG hm hr hx hxr.symm hJ)
  · intro h
    have he : x = r := Finset.mem_singleton.mp h
    subst x
    exact mem_omittedStars.mpr ⟨hr,chosen_leaf_notMem_mixedStarOmission G r J⟩

/-- Witnesses omit at least two sources, while a mixed witness omits
exactly one. No unary assumption needed for this distinction. -/
theorem rawPairHole_ne_mixedStarOmission
    {G : Finset (Finset α)} {r : α} {T J K : Finset α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hH : RawPairHole G T J) (hr : r ∈ sources G) (hK : K ⊆ isolated G) :
    T \ J ≠ mixedStarOmission G r K := by
  intro he
  have he' := congrArg (omittedStars G) he
  rw [omittedStars_sdiff_isolate_hole hH.2.1,
    omittedStars_mixedStarOmission_singleton hG hm hr hK] at he'
  have hB : omittedStars G T ∈ starBlocks G := Finset.mem_image.mpr ⟨T,hH.1,rfl⟩
  have hc := ((starBlocks_pairDesign hG hm).1 _ hB).2
  rw [he',Finset.card_singleton] at hc
  omega

theorem rawPairHoleWitnesses_disjoint_pairMaxima
    {G : Finset (Finset α)}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (K : Finset (Finset α × Finset α))
    (hK : ∀ z ∈ K, RawPairHole G z.1 z.2) :
    Disjoint (rawPairHoleWitnesses K) (starPairMaxima G) := by
  apply Finset.disjoint_left.mpr
  intro A hA hAM
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
  exact rawPairHole_notMem_pairMaxima hG hm (hK z hz) hAM

theorem rawPairHoleWitnesses_disjoint_sourceTops
    {G : Finset (Finset α)}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (K : Finset (Finset α × Finset α))
    (hK : ∀ z ∈ K, RawPairHole G z.1 z.2) :
    Disjoint (rawPairHoleWitnesses K) ((sources G).image (sourceWitnessTop G hG hm)) := by
  apply Finset.disjoint_left.mpr
  intro A hA hAM
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hAM
  exact rawPairHole_ne_sourceWitnessTop hG hm (hK z hz) hr he.symm

theorem rawPairHoleWitnesses_disjoint_mixed
    {G : Finset (Finset α)}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (K : Finset (Finset α × Finset α))
    (hK : ∀ z ∈ K, RawPairHole G z.1 z.2)
    (L : Finset (α × Finset α))
    (hL : ∀ z ∈ L, z.1 ∈ sources G ∧ z.2 ⊆ isolated G) :
    Disjoint (rawPairHoleWitnesses K)
      (L.image (fun z => mixedStarOmission G z.1 z.2)) := by
  apply Finset.disjoint_left.mpr
  intro A hA hAL
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hAL
  exact rawPairHole_ne_mixedStarOmission hG hm (hK z hz) (hL w hw).1 (hL w hw).2 he.symm

#print axioms rawPairHoleWitnesses_card
#print axioms rawPairHole_ne_mixedStarOmission
#print axioms rawPairHoleWitnesses_disjoint_pairMaxima
#print axioms rawPairHoleWitnesses_disjoint_sourceTops
#print axioms rawPairHoleWitnesses_disjoint_mixed
end FranklForcingFiber
