import ExtraRows
import TwoGroupsGeometry

/-!
# Geometry to the strengthened case 3, 4 and 5 formulas

Each geometry theorem of `ZeroGeometry`, `OneGeometry` and `TwoGroupsGeometry` builds the
numbered valuation of a normalized design (`common_model` or `high_common_model`), which
also fixes every pair and threshold variable to its geometric value.  The proofs below
repeat those proofs and add `withExtra_holds`: the same valuation satisfies the
all-group degree rows, because the normalized design is linear.
-/

namespace LatinGap.PairEncoding.Strengthen
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

/-- **Geometry → strengthened CNF, zero-overlap family (case 5).** -/
theorem zeroX_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (hno : NoOverlap D) (hlow : ∃ p : PairKey 6, UnusedLow D p) :
    ∃ v : ℕ → Bool, ∀ c ∈ withExtra zeroCNF, NumberedHolds v c := by
  obtain ⟨p, low⟩ := hlow
  obtain ⟨E, hE⟩ := zero_shape_exists lin sat size min (symNoOverlap_of hno) p low
  obtain ⟨G, hG, sorted, lexed⟩ := zero_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  refine ⟨v, withExtra_holds v hG.lin core deg ?_⟩
  refine familyCNF_holds hG.lin hG.sat hG.card hG.min zeroCodes zeroPins .zero zeroStarts v
    core deg supp count excess hG.w0 hG.w1 hG.x2 ?_ (zeroPins_holds hG v core deg)
    (noOverlap_of hG.noOv) ?_
  · intro g a b hab
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact sorted g a b h lt
    · exact hG.anchor
  · intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    exact ⟨sorted g a b h lt, lexed g a b h lt⟩

/-- **Geometry → strengthened CNF, single-overlap family (case 4).** -/
theorem oneX_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (h1 : NoTwoOnOneSide D) (h2 : NoTwoSides D)
    (hone : ∃ (p : PairKey 6) (k : Coord) (a : Fin 6), UnusedLow D p ∧ Overlap D p k a) :
    ∃ v : ℕ → Bool, ∀ c ∈ withExtra oneCNF, NumberedHolds v c := by
  obtain ⟨p, k, c, low, hc⟩ := hone
  obtain ⟨E, hE⟩ := one_shape_exists lin sat size min (symOneOverlap_of h1 h2) p k c low hc
  obtain ⟨G, hG, sorted, lexed⟩ := one_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  have order : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ archiveMinTwoDegreeOrderPairs oneCodes g →
      ¬ (g = 1 ∧ a = 0 ∧ b = 1) → freq G (g, a) ≤ freq G (g, b) := by
    intro g a b hab skip
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact sorted g a b h lt
    · exact absurd ⟨rfl, rfl, rfl⟩ skip
  have lexOK : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ familyLexPairs oneStarts g →
      freq G (g, a) ≤ freq G (g, b) ∧
        (freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b) := by
    intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    exact ⟨sorted g a b h lt, lexed g a b h lt⟩
  have all := familyCNF_holds_skipAnchor hG.lin hG.sat hG.card hG.min oneCodes onePins .one
    oneStarts v core deg supp count excess hG.w0 hG.w1 hG.x2 order (onePins_holds hG v core deg)
    (oneInvariant_of hG.ov) lexOK
  refine ⟨v, withExtra_holds v hG.lin core deg fun c hc => ?_⟩
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hc
  refine all c hm fun hin => ?_
  have : anchorOrderRows.contains c = true := List.contains_iff_mem.mpr hin
  simp only [this, Bool.not_true, Bool.false_eq_true] at hf

theorem lowX_model {δ : Diag} {E : Design 6} (hE : TwoShape δ E) (ax : LowAxis)
    (prof : NoFourHigh E ax.group) :
    ∃ v : ℕ → Bool, ∀ c ∈ withExtra (lowCNF δ ax), NumberedHolds v c := by
  obtain ⟨G, hG, sorted, lexed, -, four⟩ := two_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  have axOK : ∀ c ∈ ax.rows, NumberedHolds v c := by
    cases ax with
    | zero => exact axisZero_holds (four 0 prof) v deg
    | two =>
      refine axisTwo_holds (fun a ha => ?_) v deg
      have h4 := four 2 prof
      by_contra hn
      have hs (c : Fin 6) (hc : 3 ≤ c.val) := hG.high2 c hc
      have ne (c : Fin 6) (hc : 3 ≤ c.val) : a ≠ c := fun e => by rw [e] at ha; omega
      rcases h4 a 3 4 5 (ne 3 (by decide)) (ne 4 (by decide)) (ne 5 (by decide)) (by decide)
        (by decide) (by decide) with h | h | h | h
      · omega
      · have := hs 3 (by decide); omega
      · have := hs 4 (by decide); omega
      · have := hs 5 (by decide); omega
  exact ⟨v, withExtra_holds v hG.lin core deg (lowCNF_holds hG.lin hG.sat hG.card hG.min δ ax v
    core deg supp count excess hG.w0 hG.w1 hG.x2 (lowPins_holds hG v core deg)
    (noTwoOnOneSide_of hG.ov) sorted lexed axOK)⟩

theorem highX_model {δ : Diag} {E : Design 6} (hE : TwoShape δ E) (prof : ∀ g, NoThreeLow E g) :
    ∃ v : ℕ → Bool, ∀ c ∈ withExtra (highCNF δ), NumberedHolds v c := by
  obtain ⟨G, hG, sorted, lexed, three, -⟩ := two_sorted hE
  obtain ⟨v, core, deg, supp, count, excess, highs⟩ :=
    high_common_model hG.lin hG.sat hG.card hG.min (fun g => three g (prof g))
  exact ⟨v, withExtra_holds v hG.lin core deg (highCNF_holds hG.lin hG.sat hG.card hG.min δ v
    core deg supp count excess highs hG.w0 hG.w1 hG.x2 (twoWordPins_holds hG v core deg)
    (noTwoOnOneSide_of hG.ov) sorted lexed)⟩

/-- **Geometry → strengthened CNF, two-groups family (case 3).**  Same hypotheses as
`twoGroups_geometry_model`; the model satisfies one of the nine corrected formulas
together with the all-group degree rows. -/
theorem twoGroupsX_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D)
    (x y : Label 6) (k l : Coord) (a b : Fin 6) (hxy : x.1 ≠ y.1) (unused : ¬ Used D x y)
    (fx : freq D x = 2) (fy : freq D y = 2) (kl : k ≠ l) (xk : x.1 ≠ k) (xl : x.1 ≠ l)
    (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b))
    (prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l) :
    ∃ F ∈ twoGroupsFormulas, ∃ v : ℕ → Bool, ∀ c ∈ withExtra F, NumberedHolds v c := by
  have unused' : ¬ Used D y x := fun h => unused (used_symm h)
  rcases prof with high | px | py | pk | pl
  · obtain ⟨δ, σ, lab, -, -, -, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    exact ⟨_, highCNF_mem δ, highX_model hE fun g => noThreeLow_rename (high (σ g))⟩
  · obtain ⟨δ, σ, lab, h0, -, -, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    refine ⟨_, lowCNF_mem δ .zero, lowX_model hE .zero ?_⟩
    exact noFourHigh_rename (g := 0) (by rw [h0]; exact px)
  · obtain ⟨δ, σ, lab, h0, -, -, -, hE⟩ := two_shape_exists lin sat size min ov y x k l a b
      (Ne.symm hxy) unused' fy fx kl yk yl xk xl ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩
    refine ⟨_, lowCNF_mem δ .zero, lowX_model hE .zero ?_⟩
    exact noFourHigh_rename (g := 0) (by rw [h0]; exact py)
  · obtain ⟨δ, σ, lab, -, -, h2, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    refine ⟨_, lowCNF_mem δ .two, lowX_model hE .two ?_⟩
    exact noFourHigh_rename (g := 2) (by rw [h2]; exact pk)
  · obtain ⟨δ, σ, lab, -, -, h2, -, hE⟩ := two_shape_exists lin sat size min ov x y l k b a hxy
      unused fx fy kl.symm xl xk yl yk hb ha
    refine ⟨_, lowCNF_mem δ .two, lowX_model hE .two ?_⟩
    exact noFourHigh_rename (g := 2) (by rw [h2]; exact pl)

#print axioms zeroX_geometry_model
#print axioms oneX_geometry_model
#print axioms lowX_model
#print axioms highX_model
#print axioms twoGroupsX_geometry_model

end LatinGap.PairEncoding.Strengthen
