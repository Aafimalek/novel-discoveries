import QuartetReduction
import RealChainExclusions
import OrientationRank

/-!
# Reflection halves the asymmetric quartet cubes

The quartet `(0, 10, 21, 31)` is invariant under the label reversal `i ↦ 31 - i`.
Mirroring a real residual witness and reversing its labels gives another real
residual witness whose orientation map is `χ' a b c = χ (rev c) (rev b) (rev a)`
(`GeometricReflection.orientations_reflected`). On the four quartet triples this
reverses the bit string `(abc, abd, acd, bcd)`. Hence certificates for the five
reflection-canonical cubes `0000, 0001, 0011, 0111, 1111` already imply the
geometric conclusion; `1000, 1100, 1110` are their mirror images.

The numbered model of a witness is given explicitly (`lookup` over the
production dictionary), and its values at DIMACS variables 245, 255, 420 and
3585 are identified with the orientation bits through the checked production
rank formula `OrientationRank.production_sign_id`.
-/

namespace ES33.ExternalInput

open ES33.EndpointConcrete ES33.Numbering ES33.GeometricReflection
open Std.Tactic.BVDecide.LRAT

/-- Allowed cubes whose first bit implies the last: 0000, 0001, 0011, 0111, 1111. -/
def quartetCanonical (a b c d : Bool) : Bool :=
  quartetAllowed a b c d && (!a || d)

theorem quartetCanonical_exact : ∀ a b c d : Bool,
    quartetCanonical a b c d = true ↔
      (a, b, c, d) ∈ [(false, false, false, false), (false, false, false, true),
        (false, false, true, true), (false, true, true, true), (true, true, true, true)] := by
  decide

/-- Every allowed cube is canonical or has a canonical reversal. -/
theorem quartet_reverse_canonical : ∀ a b c d : Bool, quartetAllowed a b c d = true →
    quartetCanonical a b c d = false → quartetCanonical d c b a = true := by
  decide

/-- Explicit numbered model of the compiled formula from a typed model. -/
theorem compile_model {V : Type} [BEq V] [LawfulBEq V] {keys : List V} {F : CNF V}
    (cov : Supports keys F) {v : V → Bool} (h : Satisfies v F) :
    NumberedSatisfies (lookup keys (fun w => v w.val)) (compile keys F cov) := by
  unfold compile
  rw [satisfies_iff _ (index_pos keys)]
  simp only [lookup_index]
  intro c hc
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l, hl, hv⟩ := h c.val c.property
  exact ⟨⟨⟨l.var, cov _ c.property _ hl⟩, l.pos⟩,
    List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, hv⟩

theorem lookup_at {V : Type} [BEq V] [LawfulBEq V] {keys : List V} {x : V}
    (hx : x ∈ keys) (f : V → Bool) :
    lookup keys (fun w => f w.val) (keys.idxOf x + 1) = f x :=
  lookup_index keys (fun w => f w.val) ⟨x, hx⟩

set_option maxRecDepth 8192 in
theorem quartet_ranks :
    OrientationRank.rank (0 : Fin 32) 10 21 = 245 ∧
    OrientationRank.rank (0 : Fin 32) 10 31 = 255 ∧
    OrientationRank.rank (0 : Fin 32) 21 31 = 420 ∧
    OrientationRank.rank (10 : Fin 32) 21 31 = 3585 := by
  decide

set_option maxRecDepth 8192 in
theorem last_rank : OrientationRank.rank (29 : Fin 32) 30 31 = 4960 := by
  decide

theorem dictionary_long : 4959 ≤ (dictionary 32 7 6).length := by
  have e := OrientationRank.production_sign_id (A := 7) (B := 6)
    (a := (29 : Fin 32)) (b := 30) (c := 31) (by decide) (by decide)
  have le : (dictionary 32 7 6).idxOf (EndpointVar.sign (29 : Fin 32) 30 31) ≤
      (dictionary 32 7 6).length := List.idxOf_le_length
  rw [last_rank] at e
  omega

/-- The numbered model reads orientation bits at the production sign IDs. -/
theorem model_sign {v : Key 32 → Bool} {a b c : Fin 32} {k : Nat}
    (hab : a < b) (hbc : b < c) (hk : OrientationRank.rank a b c = k) (small : k ≤ 3585) :
    lookup (dictionary 32 7 6) (fun w => v w.val) k = v (.sign a b c) := by
  have e := OrientationRank.production_sign_id (A := 7) (B := 6) hab hbc
  rw [hk] at e
  have lt : (dictionary 32 7 6).idxOf (EndpointVar.sign a b c) < (dictionary 32 7 6).length := by
    have := dictionary_long
    omega
  rw [← e]
  exact lookup_at (List.idxOf_lt_length_iff.mp lt) v

/-- Any actual real residual witness gives an explicit model of the compiled target. -/
theorem witness_model (r : Fin 32 ↪ Plane) (h : RealWitness r) :
    NumberedSatisfies (lookup (dictionary 32 7 6) (fun w => chainVal (orientations r) w.val))
      (compile (dictionary 32 7 6) (typedRows 32 7 7 6) target32_covered) :=
  compile_model target32_covered
    (typed_of_guarded target32_goodRows (by rw [chainVal_signs]; exact h.2.2.1)
      (real_chainVal_propagates r h.2.2.1) (chainVal_excludes32 h.2.2))

private theorem sat_cube {rows : NumberedCNF} {v : Nat → Bool}
    (sat : NumberedSatisfies v rows) :
    NumberedSatisfies v (quartetRows rows (v 245) (v 255) (v 420) (v 3585)) := by
  intro row mem
  rcases List.mem_append.mp mem with original | unit
  · exact sat row original
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at unit
    rcases unit with rfl | rfl | rfl | rfl
    · cases h : v 245 <;> simp [h, numberedHolds]
    · cases h : v 255 <;> simp [h, numberedHolds]
    · cases h : v 420 <;> simp [h, numberedHolds]
    · cases h : v 3585 <;> simp [h, numberedHolds]

/-- A witness's own orientation bits on the quartet select an allowed cube
whose rows (exact parent plus four units) its numbered model satisfies. -/
theorem witness_cube {bytes : List UInt8} {parent : Document}
    (parentAccepted : parseTarget32 bytes = some parent)
    (packetAccepted : checkQuartetPacket parent = true)
    (r : Fin 32 ↪ Plane) (h : RealWitness r) :
    quartetAllowed (orientations r 0 10 21) (orientations r 0 10 31)
        (orientations r 0 21 31) (orientations r 10 21 31) = true ∧
      ∃ v, NumberedSatisfies v (quartetRows parent.rows (orientations r 0 10 21)
        (orientations r 0 10 31) (orientations r 0 21 31) (orientations r 10 21 31)) := by
  have rows := (parseTarget32_sound parentAccepted).2.2.2
  have sat : NumberedSatisfies
      (lookup (dictionary 32 7 6) (fun w => chainVal (orientations r) w.val)) parent.rows := by
    rw [rows]
    exact witness_model r h
  have b1 := model_sign (v := chainVal (orientations r)) (a := 0) (b := 10) (c := 21)
    (by decide) (by decide) quartet_ranks.1 (by decide)
  have b2 := model_sign (v := chainVal (orientations r)) (a := 0) (b := 10) (c := 31)
    (by decide) (by decide) quartet_ranks.2.1 (by decide)
  have b3 := model_sign (v := chainVal (orientations r)) (a := 0) (b := 21) (c := 31)
    (by decide) (by decide) quartet_ranks.2.2.1 (by decide)
  have b4 := model_sign (v := chainVal (orientations r)) (a := 10) (b := 21) (c := 31)
    (by decide) (by decide) quartet_ranks.2.2.2 (by decide)
  have allowed := quartetAllowed_of_satisfies
    (fun row hr => sat row (checkQuartetPacket_sound packetAccepted row hr))
  have cube := sat_cube sat
  rw [b1, b2, b3, b4] at allowed cube
  exact ⟨allowed, _, cube⟩

theorem reflected_quartet (r : Fin 32 ↪ Plane) :
    orientations (reflected r) 0 10 21 = orientations r 10 21 31 ∧
    orientations (reflected r) 0 10 31 = orientations r 0 21 31 ∧
    orientations (reflected r) 0 21 31 = orientations r 0 10 31 ∧
    orientations (reflected r) 10 21 31 = orientations r 0 10 21 := by
  rw [orientations_reflected]
  simp only [reverseSigns]
  have r0 : Fin.rev (0 : Fin 32) = 31 := by decide
  have r10 : Fin.rev (10 : Fin 32) = 21 := by decide
  have r21 : Fin.rev (21 : Fin 32) = 10 := by decide
  have r31 : Fin.rev (31 : Fin 32) = 0 := by decide
  rw [r0, r10, r21, r31]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Certificates for the five reflection-canonical quartet cubes suffice:
every general-position 33-point configuration has a convex seven-subset. -/
theorem es33_of_parsed_target32_canonical_quartet_lrats {bytes : List UInt8} {parent : Document}
    (parentAccepted : parseTarget32 bytes = some parent)
    (packetAccepted : checkQuartetPacket parent = true)
    {cubeBytes : Bool → Bool → Bool → Bool → List UInt8}
    {actions : Bool → Bool → Bool → Bool → Array IntAction}
    (verified : ∀ a b c d, quartetCanonical a b c d = true →
      checkParsedQuartetProof parent (cubeBytes a b c d) a b c d (actions a b c d) = .ok true)
    (p : Fin 33 ↪ Plane) (gp : GeneralPositionAll p) :
    ∃ s : Finset Plane, s ⊆ Finset.univ.map p ∧ s.card = 7 ∧ ConvexPosition s := by
  by_contra bad
  obtain ⟨r, hr⟩ := es33_counterexample_gives_real_witness p gp bad
  obtain ⟨allowed, model⟩ := witness_cube parentAccepted packetAccepted r hr
  cases canon : quartetCanonical (orientations r 0 10 21) (orientations r 0 10 31)
      (orientations r 0 21 31) (orientations r 10 21 31)
  · have flip := quartet_reverse_canonical _ _ _ _ allowed canon
    obtain ⟨_, model'⟩ := witness_cube parentAccepted packetAccepted _ (reflected_witness hr)
    obtain ⟨e1, e2, e3, e4⟩ := reflected_quartet r
    rw [e1, e2, e3, e4] at model'
    exact parsed_quartet_unsat_of_checked (verified _ _ _ _ flip) model'
  · exact parsed_quartet_unsat_of_checked (verified _ _ _ _ canon) model

#print axioms quartetCanonical_exact
#print axioms compile_model
#print axioms model_sign
#print axioms witness_model
#print axioms witness_cube
#print axioms reflected_quartet
#print axioms es33_of_parsed_target32_canonical_quartet_lrats

end ES33.ExternalInput
