import SmallRelabel

/-!
# A refined matching bound

The private matching lemmas below are copied verbatim from `LatinGap.lean`
(`Matching` through `sum_split`), where they prove
`LatinGap.matching_frequency_bound`.  The refined statement keeps the exact
frequencies of the neighbours of the fixed label instead of bounding them by
the minimum:

    2|D| ≥ Σ_{a ∈ N(x,i)} f(i,a) + Σ_{b ∈ N(x,j)} f(j,b) + q² + (q−t)²,  q = n − f(x).

For a normalized design of minimum frequency one this gives
`f(i,0) + f(j,0) + 25 ≤ 2|D|` for distinct coordinates `i, j ≠ 0`.
-/

namespace LatinGap.Small

open Finset

section Matching

variable {n : ℕ} {D : Design n}

/-- A matching of unused pairs between two specified pools of values. -/
private def Matching (D : Design n) (i j : Coord) (U V : Finset (Fin n))
    (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ T, p.1 ∈ U ∧ p.2 ∈ V ∧ ¬Used D (i, p.1) (j, p.2)) ∧
  Set.InjOn Prod.fst (↑T : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (↑T : Set (Fin n × Fin n))

/-- An injective projection stays injective when an unused value is inserted. -/
private theorem injOn_insert_fresh {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {S : Finset α} {p : α}
    (hf : Set.InjOn f ↑S) (hp : f p ∉ S.image f) :
    Set.InjOn f (↑(insert p S) : Set α) := by
  intro a ha b hb he
  change a ∈ insert p S at ha
  change b ∈ insert p S at hb
  rcases mem_insert.mp ha with rfl | haS
  · rcases mem_insert.mp hb with rfl | hbS
    · rfl
    · exact (hp (he.symm ▸ mem_image_of_mem f hbS)).elim
  · rcases mem_insert.mp hb with rfl | hbS
    · exact (hp (he ▸ mem_image_of_mem f haS)).elim
    · exact hf haS hbS he

/-- A pair of unmatched endpoints can be appended to a matching. -/
private theorem matching_insert {i j : Coord} {U V : Finset (Fin n)}
    {T : Finset (Fin n × Fin n)} {p : Fin n × Fin n}
    (hT : Matching D i j U V T) (hu : p.1 ∈ U) (hv : p.2 ∈ V)
    (hp : ¬Used D (i, p.1) (j, p.2))
    (hfix : p.1 ∉ T.image Prod.fst) (hsix : p.2 ∉ T.image Prod.snd) :
    Matching D i j U V (insert p T) := by
  refine ⟨?_, injOn_insert_fresh hT.2.1 hfix, injOn_insert_fresh hT.2.2 hsix⟩
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · exact ⟨hu, hv, hp⟩
  · exact hT.1 r hr

/-- Removing an edge from a matching preserves the matching. -/
private theorem matching_erase {i j : Coord} {U V : Finset (Fin n)}
    {T : Finset (Fin n × Fin n)} {p : Fin n × Fin n} (hT : Matching D i j U V T) :
    Matching D i j U V (T.erase p) :=
  ⟨fun r hr => hT.1 r (erase_subset p T hr),
    hT.2.1.mono (by simp),
    hT.2.2.mono (by simp)⟩

/-- There is a matching whose cardinality dominates every other matching. -/
private theorem exists_max_matching (i j : Coord) (U V : Finset (Fin n)) :
    ∃ T : Finset (Fin n × Fin n), Matching D i j U V T ∧
      ∀ R : Finset (Fin n × Fin n), Matching D i j U V R → R.card ≤ T.card := by
  classical
  let pool := (univ : Finset (Fin n × Fin n)).powerset.filter (Matching D i j U V)
  have he : ∅ ∈ pool := by
    simp [pool, Matching, Set.InjOn]
  obtain ⟨T, hT, hmax⟩ := exists_max_image pool card ⟨∅, he⟩
  exact ⟨T, (mem_filter.mp hT).2, fun R hR => hmax R (by simp [pool, hR])⟩

/-- Unmatched values across a maximum matching always form a used pair. -/
private theorem unmatched_used {i j : Coord} {U V : Finset (Fin n)}
    {T : Finset (Fin n × Fin n)} (hT : Matching D i j U V T)
    (hmax : ∀ R, Matching D i j U V R → R.card ≤ T.card)
    {a b : Fin n} (ha : a ∈ U \ T.image Prod.fst) (hb : b ∈ V \ T.image Prod.snd) :
    Used D (i, a) (j, b) := by
  classical
  by_contra hnot
  obtain ⟨haU, haT⟩ := mem_sdiff.mp ha
  obtain ⟨hbV, hbT⟩ := mem_sdiff.mp hb
  have h := hmax _ (matching_insert (p := (a, b)) hT haU hbV hnot haT hbT)
  have hp : (a, b) ∉ T := fun hp => haT (mem_image_of_mem _ hp)
  rw [card_insert_of_notMem hp] at h
  omega

/-- An unmatched pair and a matching edge cannot be the ends of a
length-three augmenting path of unused pairs. -/
private theorem unmatched_augment {i j : Coord} {U V : Finset (Fin n)}
    {T : Finset (Fin n × Fin n)} (hT : Matching D i j U V T)
    (hmax : ∀ R, Matching D i j U V R → R.card ≤ T.card)
    {a b : Fin n} (ha : a ∈ U \ T.image Prod.fst) (hb : b ∈ V \ T.image Prod.snd)
    {p : Fin n × Fin n} (hp : p ∈ T) :
    Used D (i, a) (j, p.2) ∨ Used D (i, p.1) (j, b) := by
  classical
  by_contra! hnot
  obtain ⟨haU, haT⟩ := mem_sdiff.mp ha
  obtain ⟨hbV, hbT⟩ := mem_sdiff.mp hb
  have both := hT.1 p hp
  let rest := T.erase p
  have hrest := matching_erase (p := p) hT
  have not_fst : p.1 ∉ rest.image Prod.fst := by
    intro he
    obtain ⟨r, hr, he⟩ := mem_image.mp he
    exact (mem_erase.mp hr).1 (hT.2.1 (erase_subset _ _ hr) hp he)
  have not_snd : p.2 ∉ rest.image Prod.snd := by
    intro he
    obtain ⟨r, hr, he⟩ := mem_image.mp he
    exact (mem_erase.mp hr).1 (hT.2.2 (erase_subset _ _ hr) hp he)
  have ba : b ∉ rest.image Prod.snd := fun h => hbT (image_subset_image (erase_subset _ _) h)
  have ab : a ∉ rest.image Prod.fst := fun h => haT (image_subset_image (erase_subset _ _) h)
  have hadd := matching_insert (p := (a, p.2)) hrest haU both.2.1 hnot.1 ab not_snd
  have ha_ne : p.1 ≠ a := fun h => haT (h ▸ mem_image_of_mem _ hp)
  have hb_ne : b ≠ p.2 := fun h => hbT (h.symm ▸ mem_image_of_mem _ hp)
  have hmore := matching_insert (p := (p.1, b)) hadd both.1 hbV hnot.2
    (by intro h; rw [image_insert, mem_insert] at h; exact h.elim ha_ne not_fst)
    (by intro h; rw [image_insert, mem_insert] at h; exact h.elim hb_ne ba)
  have hc := hmax _ hmore
  have hpa : (a, p.2) ∉ rest := fun h => ab (mem_image_of_mem _ h)
  have hpb : (p.1, b) ∉ insert (a, p.2) rest := by
    intro he
    rcases mem_insert.mp he with he | he
    · exact ha_ne (congrArg Prod.fst he)
    · exact ba (mem_image_of_mem _ he)
  rw [card_insert_of_notMem hpb, card_insert_of_notMem hpa] at hc
  change (T.erase p).card + 1 + 1 ≤ T.card at hc
  have horig := card_erase_add_one hp
  omega

/-- Each matched edge forces every label unused with the fixed label in
the fourth coordinate to occur with one or both of its two endpoints. -/
private theorem matched_covers (hM : Saturated D) {x : Label n} {i j k : Coord}
    (hi : x.1 ≠ i) (hj : x.1 ≠ j) (hk : x.1 ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : Fin n} (ha : a ∈ unused D x i) (hb : b ∈ unused D x j)
    (hc : c ∈ unused D x k) (hab : ¬Used D (i, a) (j, b)) :
    Used D (i, a) (k, c) ∨ Used D (j, b) (k, c) := by
  by_cases h : Used D (i, a) (k, c)
  · exact Or.inl h
  · exact Or.inr (candidate_rectangle hM hi hj hk hij hik hjk
      ((mem_unused hi).1 ha)
      ((mem_candidates hj hij).2 ⟨(mem_unused hj).1 hb, hab⟩)
      ((mem_candidates hk hik).2 ⟨(mem_unused hk).1 hc, h⟩))


/-- The unmatched endpoints force enough used neighbors in their opposite
coordinates, by counting the matching edges that cannot be augmented. -/
private theorem unmatched_freq_sum (hD : Linear D) {i j : Coord} (hij : i ≠ j)
    {U V : Finset (Fin n)} {T : Finset (Fin n × Fin n)}
    (hT : Matching D i j U V T)
    (hmax : ∀ R, Matching D i j U V R → R.card ≤ T.card)
    {a b : Fin n} (ha : a ∈ U \ T.image Prod.fst) (hb : b ∈ V \ T.image Prod.snd) :
    (U \ T.image Prod.fst).card + (V \ T.image Prod.snd).card + T.card ≤
      freq D (i, a) + freq D (j, b) := by
  classical
  let L := T.filter fun p => Used D (i, p.1) (j, b)
  let R := T.filter fun p => Used D (i, a) (j, p.2)
  have hL : L ⊆ T := filter_subset _ _
  have hR : R ⊆ T := filter_subset _ _
  have hcover : T = L ∪ R := by
    apply le_antisymm _ (union_subset hL hR)
    intro p hp
    rcases unmatched_augment hT hmax ha hb hp with h | h
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp, h⟩))
  have hcard : T.card ≤ L.card + R.card := by
    rw [hcover]
    exact card_union_le _ _
  have hleft : (U \ T.image Prod.fst).card + L.card ≤ freq D (j, b) := by
    have hd : Disjoint (U \ T.image Prod.fst) (L.image Prod.fst) := by
      rw [Finset.disjoint_left]
      intro a ha' he
      exact (mem_sdiff.mp ha').2 (image_subset_image hL he)
    rw [← card_image_of_injOn (hT.2.1.mono (by simpa using hL)), ← card_union_of_disjoint hd,
      ← card_neighbors hD hij.symm]
    apply card_le_card
    intro a h
    rcases mem_union.mp h with h | h
    · exact (mem_neighbors hij.symm).2 (used_symm (unmatched_used hT hmax h hb))
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (mem_neighbors hij.symm).2 (used_symm (mem_filter.mp hp).2)
  have hright : (V \ T.image Prod.snd).card + R.card ≤ freq D (i, a) := by
    have hd : Disjoint (V \ T.image Prod.snd) (R.image Prod.snd) := by
      rw [Finset.disjoint_left]
      intro b hb' he
      exact (mem_sdiff.mp hb').2 (image_subset_image hR he)
    rw [← card_image_of_injOn (hT.2.2.mono (by simpa using hR)), ← card_union_of_disjoint hd,
      ← card_neighbors hD hij]
    apply card_le_card
    intro b h
    rcases mem_union.mp h with h | h
    · exact (mem_neighbors hij).2 (unmatched_used hT hmax ha h)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (mem_neighbors hij).2 (mem_filter.mp hp).2
  omega

/-- Sum a pointwise bound over an arbitrary pairing of two equal-size sets. -/
private theorem sum_two_pools {A B : Finset (Fin n)} {f g : Fin n → ℕ} {a : ℕ}
    (hcard : A.card = B.card) (h : ∀ x ∈ A, ∀ y ∈ B, a ≤ f x + g y) :
    A.card * a ≤ (∑ x ∈ A, f x) + (∑ y ∈ B, g y) := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using hcard)
  have hsum : (∑ x : A, a) ≤ ∑ x : A, (f x + g (e x)) := by
    apply sum_le_sum
    intro x _
    exact h x x.property (e x) (e x).property
  rw [sum_add_distrib] at hsum
  have he : (∑ x : A, g (e x)) = ∑ y : B, g y := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he, Finset.univ_eq_attach A, Finset.univ_eq_attach B, sum_attach, sum_attach] at hsum
  simpa [sum_const, smul_eq_mul] using hsum

/-- The frequencies in a coordinate split between the neighbors of a label,
the matched values outside its neighborhood, and the unmatched values. -/
private theorem sum_split {x : Label n} {i : Coord} {M : Finset (Fin n)}
    (hM : M ⊆ unused D x i) :
    (∑ a ∈ neighbors D x i, freq D (i, a)) +
      (∑ a ∈ M, freq D (i, a)) +
      (∑ a ∈ unused D x i \ M, freq D (i, a)) = D.card := by
  classical
  have h1 := sum_sdiff (f := fun a => freq D (i, a)) hM
  have h2 := sum_sdiff (f := fun a => freq D (i, a))
    (subset_univ (neighbors D x i))
  rw [sum_freq] at h2
  change (∑ a ∈ unused D x i, freq D (i, a)) +
    (∑ a ∈ neighbors D x i, freq D (i, a)) = D.card at h2
  omega

/-- The refined matching inequality. -/
theorem matching_refined (hD : Linear D) (hM : Saturated D) {x : Label n}
    {i j k : Coord} (hi : x.1 ≠ i) (hj : x.1 ≠ j) (hk : x.1 ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ t ≤ n - freq D x, (∑ a ∈ neighbors D x i, freq D (i, a)) +
      (∑ b ∈ neighbors D x j, freq D (j, b)) + (n - freq D x) ^ 2 +
      (n - freq D x - t) ^ 2 ≤ 2 * D.card := by
  classical
  let q := n - freq D x
  let U := unused D x i
  let V := unused D x j
  let W := unused D x k
  have cU : U.card = q := by simp [U, q, card_unused hD hi]
  have cV : V.card = q := by simp [V, q, card_unused hD hj]
  have cW : W.card = q := by simp [W, q, card_unused hD hk]
  obtain ⟨T, hT, hmax⟩ := exists_max_matching (D := D) i j U V
  let t := T.card
  let A := T.image Prod.fst
  let B := T.image Prod.snd
  have hAU : A ⊆ U := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact (hT.1 p hp).1
  have hBV : B ⊆ V := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact (hT.1 p hp).2.1
  have cA : A.card = t := card_image_of_injOn hT.2.1
  have cB : B.card = t := card_image_of_injOn hT.2.2
  have ht : t ≤ q := by simpa [cA, cU] using card_le_card hAU
  have cU' : (U \ A).card = q-t := by rw [card_sdiff_of_subset hAU, cU, cA]
  have cV' : (V \ B).card = q-t := by rw [card_sdiff_of_subset hBV, cV, cB]
  have cover {p : Fin n × Fin n} (hp : p ∈ T) {c : Fin n} (hc : c ∈ W) :
      Used D (i, p.1) (k, c) ∨ Used D (j, p.2) (k, c) := by
    obtain ⟨ha, hb, hab⟩ := hT.1 p hp
    exact matched_covers hM hi hj hk hij hik hjk ha hb hc hab
  have sum_matched : t*q ≤
      (∑ a ∈ A, freq D (i, a)) + (∑ b ∈ B, freq D (j, b)) := by
    rw [show (∑ a ∈ A, freq D (i, a)) = ∑ p ∈ T, freq D (i, p.1) by
      exact sum_image hT.2.1]
    rw [show (∑ b ∈ B, freq D (j, b)) = ∑ p ∈ T, freq D (j, p.2) by
      exact sum_image hT.2.2]
    rw [← sum_add_distrib, ← show (∑ _ ∈ T, q) = t*q by simp [t]]
    apply sum_le_sum
    intro p hp
    have hsub : W ⊆ neighbors D (i, p.1) k ∪ neighbors D (j, p.2) k := by
      intro c hc
      exact mem_union.mpr ((cover hp hc).imp (mem_neighbors hik).2 (mem_neighbors hjk).2)
    rw [← cW, ← card_neighbors hD hik, ← card_neighbors hD hjk]
    exact (card_le_card hsub).trans (card_union_le _ _)
  have sum_unmatched : (q-t)*(q+(q-t)) ≤
      (∑ a ∈ U \ A, freq D (i, a)) + (∑ b ∈ V \ B, freq D (j, b)) := by
    rw [← cU']
    apply sum_two_pools (cU'.trans cV'.symm)
    intro a ha b hb
    have hh := unmatched_freq_sum hD hij hT hmax ha hb
    rw [cU', cV'] at hh
    omega
  have splitA := sum_split (x := x) hAU
  have splitB := sum_split (x := x) hBV
  change (∑ a ∈ neighbors D x i, freq D (i, a)) +
    (∑ a ∈ A, freq D (i, a)) + (∑ a ∈ U \ A, freq D (i, a)) = D.card at splitA
  change (∑ a ∈ neighbors D x j, freq D (j, a)) +
    (∑ a ∈ B, freq D (j, a)) + (∑ a ∈ V \ B, freq D (j, a)) = D.card at splitB
  have score : q ^ 2 + (q-t) ^ 2 = t*q + (q-t)*(q+(q-t)) := by
    have hsum := Nat.sub_add_cancel ht
    nlinarith
  refine ⟨t, ht, ?_⟩
  change _ + _ + q ^ 2 + (q - t) ^ 2 ≤ _
  rw [Nat.add_assoc _ (q ^ 2), score]
  omega

end Matching

/-- In a normalized design of minimum frequency one, the anchor neighbours obey
`f(i,0) + f(j,0) + 25 ≤ 2|D|`. -/
theorem anchor_pair_bound {D : Design 6} (hL : Linear D) (hS : Saturated D)
    (hN : Normal D 1) {i j : Coord} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    freq D (i, 0) + freq D (j, 0) + 25 ≤ 2 * D.card := by
  classical
  obtain ⟨k, hk0, hki, hkj⟩ : ∃ k : Coord, k ≠ 0 ∧ k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have hw : (fun c : Coord => if c = 0 then (0 : Fin 6) else 0) ∈ D :=
    hN.anchorWords 0 (by norm_num)
  have hinc : incident D ((0 : Coord), (0 : Fin 6)) =
      {fun c : Coord => if c = 0 then (0 : Fin 6) else 0} := by
    have hmem : (fun c : Coord => if c = 0 then (0 : Fin 6) else 0) ∈
        incident D ((0 : Coord), (0 : Fin 6)) := mem_filter.mpr ⟨hw, by simp⟩
    have hcard : (incident D ((0 : Coord), (0 : Fin 6))).card = 1 := hN.anchor
    obtain ⟨w, hw'⟩ := card_eq_one.mp hcard
    rw [hw'] at hmem ⊢
    rw [mem_singleton.mp hmem]
  have hnb (l : Coord) : neighbors D ((0 : Coord), (0 : Fin 6)) l = {0} := by
    simp [neighbors, hinc]
  obtain ⟨t, -, hb⟩ := matching_refined (D := D) (x := ((0 : Coord), (0 : Fin 6))) hL hS
    (Ne.symm hi) (Ne.symm hj) (Ne.symm hk0) hij (Ne.symm hki) (Ne.symm hkj)
  rw [hnb, hnb, hN.anchor] at hb
  simp only [sum_singleton] at hb
  have : 25 ≤ (6 - 1) ^ 2 + (6 - 1 - t) ^ 2 := by norm_num
  omega

end LatinGap.Small

#print axioms LatinGap.Small.matching_refined
#print axioms LatinGap.Small.anchor_pair_bound
