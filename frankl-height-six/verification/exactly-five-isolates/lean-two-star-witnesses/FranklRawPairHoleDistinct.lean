import FranklPairMixedCounting

/- Static draft, not compiled. -/
namespace FranklForcingFiber
variable {α : Type*} [DecidableEq α]

private theorem twoStar_chosen_leaf_mem_leaves {G : Finset (Finset α)} {r : α}
    (hr : r ∈ sources G) : starLeaf G r ∈ leaves G := by
  have hrG := (mem_sources.mp hr).1
  obtain ⟨hne,hF⟩ := starLeaf_spec hr
  exact mem_leaves.mpr ⟨mem_ground_of_forces hrG hF,r,hrG,hne,hF⟩

private theorem twoStar_chosen_leaf_notMem_isolates {G : Finset (Finset α)} {r : α}
    (hr : r ∈ sources G) : starLeaf G r ∉ isolated G := by
  intro h
  exact (mem_isolated.mp h).2.2 (twoStar_chosen_leaf_mem_leaves hr)

theorem starLeaf_mem_sdiff_iff_of_isolate_hole {G : Finset (Finset α)}
    {T J : Finset α} {r : α} (hr : r ∈ sources G) (hJ : J ⊆ isolated G) :
    starLeaf G r ∈ T \ J ↔ starLeaf G r ∈ T := by
  exact ⟨fun h => (Finset.mem_sdiff.mp h).1,
    fun h => Finset.mem_sdiff.mpr ⟨h,fun hj => twoStar_chosen_leaf_notMem_isolates hr (hJ hj)⟩⟩

/-- Deleting isolated points never changes the omitted-star label,
including when the old raw maximum already lacked other isolates. -/
theorem omittedStars_sdiff_isolate_hole {G : Finset (Finset α)}
    {T J : Finset α} (hJ : J ⊆ isolated G) :
    omittedStars G (T \ J) = omittedStars G T := by
  ext r
  constructor
  · intro h
    obtain ⟨hr,hn⟩ := mem_omittedStars.mp h
    exact mem_omittedStars.mpr ⟨hr,
      fun he => hn ((starLeaf_mem_sdiff_iff_of_isolate_hole hr hJ).mpr he)⟩
  · intro h
    obtain ⟨hr,hn⟩ := mem_omittedStars.mp h
    exact mem_omittedStars.mpr ⟨hr,
      fun he => hn ((starLeaf_mem_sdiff_iff_of_isolate_hole hr hJ).mp he)⟩

/-- Each index records the actual raw block maximum and a nonempty
hole inside that maximum, consisting entirely of isolated points. -/
def RawPairHole (G : Finset (Finset α)) (T J : Finset α) : Prop :=
  T ∈ starPairMaxima G ∧ J ⊆ isolated G ∧ J ⊆ T ∧ J.Nonempty ∧ T \ J ∈ G

theorem rawPairHole_of_relative_omission {G : Finset (Finset α)}
    {p q : α} {J : Finset α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hp : p ∈ sources G) (hq : q ∈ sources G) (hpq : p ≠ q)
    (hI : J ⊆ isolated G) (hne : J.Nonempty)
    (hJ : J ∈ starPairTrueComplement G p q) :
    RawPairHole G (starPairMax G p q) J := by
  have hSub : J ⊆ ground (compressedStarPair G p q) := mem_complementOn_subset hJ
  have hJT : J ⊆ starPairMax G p q := by
    rw [compressedStarPair_ground_eq_inter] at hSub
    exact hSub.trans Finset.inter_subset_left
  exact ⟨starPairMax_mem hp hq hpq,hI,hJT,hne,
    (Finset.mem_filter.mp (raw_pairMax_sdiff_mem_of_isolate_atom_omission
      hG hm hp hq hpq hI hJ)).1⟩

theorem rawPairHole_sdiff_ne_top {G : Finset (Finset α)} {T J : Finset α}
    (hH : RawPairHole G T J) : T \ J ≠ T := by
  obtain ⟨x,hx⟩ := hH.2.2.2.1
  intro he
  have hx' : x ∈ T \ J := he.symm ▸ hH.2.2.1 hx
  exact (Finset.mem_sdiff.mp hx').2 hx

theorem rawPairHole_ne_ground {G : Finset (Finset α)} {T J : Finset α}
    (hH : RawPairHole G T J) : T \ J ≠ ground G := by
  obtain ⟨p,hp,q,hq,hpq,he⟩ := mem_starPairMaxima.mp hH.1
  have hpL := twoStar_chosen_leaf_mem_leaves hp
  have hpT : starLeaf G p ∉ T := he ▸ starPairMax_omit_left G p q
  intro h
  have hpA : starLeaf G p ∈ T \ J := h.symm ▸ (mem_leaves.mp hpL).1
  exact hpT (Finset.mem_sdiff.mp hpA).1

theorem rawPairHole_ne_avoid {G : Finset (Finset α)} {T J : Finset α} {v : α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G) (hH : RawPairHole G T J) :
    T \ J ≠ avoid G v := by
  obtain ⟨p,hp,q,hq,hpq,he⟩ := mem_starPairMaxima.mp hH.1
  obtain ⟨hps,hFp⟩ := starLeaf_spec hp
  obtain ⟨hqt,hFq⟩ := starLeaf_spec hq
  obtain ⟨_,_,hne,_,hsT,htT⟩ := cross_pair_terminal_data hG hm
    (mem_sources.mp hp).1 (mem_sources.mp hq).1 hpq hps hqt hFp hFq
  have hpT : starLeaf G p ∉ T := he ▸ starPairMax_omit_left G p q
  have hqT : starLeaf G q ∉ T := he ▸ starPairMax_omit_right G p q
  intro h
  have hpn : starLeaf G p ∉ avoid G v := fun hh => hpT (Finset.mem_sdiff.mp (h.symm ▸ hh)).1
  have hqn : starLeaf G q ∉ avoid G v := fun hh => hqT (Finset.mem_sdiff.mp (h.symm ▸ hh)).1
  have hpv : v = starLeaf G p := hsT ((notMem_avoid_iff_forces G v _).mp hpn)
  have hqv : v = starLeaf G q := htT ((notMem_avoid_iff_forces G v _).mp hqn)
  exact hne (hqv.symm.trans hpv)

theorem rawPairHole_ne_sourceWitnessTop {G : Finset (Finset α)} {T J : Finset α}
    {v : α} (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hH : RawPairHole G T J) (hv : v ∈ sources G) :
    T \ J ≠ sourceWitnessTop G hG hm v := by
  obtain ⟨p,hp,q,hq,hpq,he⟩ := mem_starPairMaxima.mp hH.1
  have hpL := twoStar_chosen_leaf_mem_leaves hp
  have hpT : starLeaf G p ∉ T := he ▸ starPairMax_omit_left G p q
  have hpW := (sourceWitnessTop_spec hG hm hv).2.2.2.1 hpL
  intro h
  have hpA : starLeaf G p ∈ T \ J := h.symm ▸ hpW
  exact hpT (Finset.mem_sdiff.mp hpA).1

theorem rawPairHole_notMem_pairMaxima {G : Finset (Finset α)} {T J : Finset α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G) (hH : RawPairHole G T J) :
    T \ J ∉ starPairMaxima G := by
  intro hA
  have he : T \ J = T := omittedStars_injOn_pairMaxima hG hm hA hH.1
    (omittedStars_sdiff_isolate_hole hH.2.1)
  exact rawPairHole_sdiff_ne_top hH he

/-- Both the omission block and the actual deleted coordinates are
recoverable from the resulting witness. -/
theorem rawPairHole_injective {G : Finset (Finset α)} {T U J K : Finset α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hT : RawPairHole G T J) (hU : RawPairHole G U K)
    (he : T \ J = U \ K) : T = U ∧ J = K := by
  have hEq := congrArg (omittedStars G) he
  rw [omittedStars_sdiff_isolate_hole hT.2.1,omittedStars_sdiff_isolate_hole hU.2.1] at hEq
  have hTU := omittedStars_injOn_pairMaxima hG hm hT.1 hU.1 hEq
  subst U
  have hs := congrArg (fun A : Finset α => T \ A) he
  change T \ (T \ J) = T \ (T \ K) at hs
  rw [Finset.sdiff_sdiff_eq_self hT.2.2.1,Finset.sdiff_sdiff_eq_self hU.2.2.1] at hs
  exact ⟨rfl,hs⟩

/-- An exterior pair-hole witness can be passed to the standard
both-containing count without any isolates-cardinality hypothesis. -/
theorem rawPairHole_noncanonical_containing {G : Finset (Finset α)}
    {T J : Finset α} {p q : α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hH : RawPairHole G T J) (hp : p ∈ sources G) (hq : q ∈ sources G)
    (hpN : p ∉ omittedStars G T) (hqN : q ∉ omittedStars G T) :
    T \ J ∈ G ∧ starLeaf G p ∈ T \ J ∧ starLeaf G q ∈ T \ J ∧
      T \ J ≠ ground G ∧ ∀ v ∈ ground G, T \ J ≠ avoid G v := by
  classical
  have hpT : starLeaf G p ∈ T := by by_contra hn; exact hpN (mem_omittedStars.mpr ⟨hp,hn⟩)
  have hqT : starLeaf G q ∈ T := by by_contra hn; exact hqN (mem_omittedStars.mpr ⟨hq,hn⟩)
  exact ⟨hH.2.2.2.2,
    (starLeaf_mem_sdiff_iff_of_isolate_hole hp hH.2.1).mpr hpT,
    (starLeaf_mem_sdiff_iff_of_isolate_hole hq hH.2.1).mpr hqT,
    rawPairHole_ne_ground hH,fun _ _ => rawPairHole_ne_avoid hG hm hH⟩

#print axioms omittedStars_sdiff_isolate_hole
#print axioms rawPairHole_of_relative_omission
#print axioms rawPairHole_ne_avoid
#print axioms rawPairHole_ne_sourceWitnessTop
#print axioms rawPairHole_notMem_pairMaxima
#print axioms rawPairHole_injective
#print axioms rawPairHole_noncanonical_containing
end FranklForcingFiber
