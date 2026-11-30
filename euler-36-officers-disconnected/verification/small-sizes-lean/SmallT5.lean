import SmallMatchLink

/-!
# A perfect unused matching next to a frequency-one anchor

Let `D` be normalized with minimum frequency one, so `(0,0)` lies only in the word
`(0,0,0,0)`.  Let `i, j, k` be the three nonzero coordinates.  If the five pairs
`(i,a)`, `(j,π a)` (`a = 1..5`, `π` a permutation of `1..5`) are all unused, then every
nonzero label `z` of coordinate `k` meets `(i,a)` or `(j,π a)` for each `a` (the word
`(0,a,π a,z)` cannot be added), so `2 f(k,z) ≥ 5` and `f(k,z) ≥ 3`.  Summing over
coordinate `k`: `f(k,0) + 15 ≤ |D|`.

The clause family `chkT5` (gen.py `--t5`): `[¬T(k,0,N-14), P(i,j,1,π1), …, P(i,j,5,π5)]`.
-/

namespace LatinGap.Small

open Finset

variable {D : Design 6}

/-- The anchor `(0,0)` is unused with every nonzero label of another coordinate. -/
theorem anchor_unused (hN : Normal D 1) {l : Coord} {b : Fin 6} (hb : b ≠ 0) :
    ¬ Used D ((0 : Coord), (0 : Fin 6)) (l, b) := by
  classical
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
  rintro ⟨-, w, hwD, hw0, hwl⟩
  have hmem : w ∈ incident D ((0 : Coord), (0 : Fin 6)) := mem_filter.mpr ⟨hwD, hw0⟩
  rw [hinc, mem_singleton] at hmem
  subst hmem
  simp only [ite_self] at hwl
  exact hb hwl.symm

theorem coord_cases {i j k : Coord} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (c : Coord) : c = 0 ∨ c = i ∨ c = j ∨ c = k := by
  revert hi hj hk hij hik hjk; revert i j k c; decide

/-- An unused pair `(i,a)`, `(j,b)` of nonzero labels: every nonzero label of `k` meets one. -/
theorem cover_of_unused (hS : Saturated D) (hN : Normal D 1) {i j k : Coord} (hi : i ≠ 0)
    (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b z : Fin 6}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) (hu : ¬ Used D (i, a) (j, b)) :
    Used D (k, z) (i, a) ∨ Used D (k, z) (j, b) := by
  classical
  let w : Word 6 := fun c => if c = i then a else if c = j then b else if c = k then z else 0
  have w0 : w 0 = 0 := by simp [w, Ne.symm hi, Ne.symm hj, Ne.symm hk]
  have wi : w i = a := by simp [w]
  have wj : w j = b := by simp [w, Ne.symm hij]
  have wk : w k = z := by simp [w, Ne.symm hik, Ne.symm hjk]
  obtain ⟨p, q, h⟩ := hS w
  have hpq := used_coord_ne h
  rcases coord_cases hi hj hk hij hik hjk p with rfl | rfl | rfl | rfl <;>
  rcases coord_cases hi hj hk hij hik hjk q with rfl | rfl | rfl | rfl <;>
  simp only [w0, wi, wj, wk] at h hpq <;>
  first
    | exact absurd rfl hpq
    | exact absurd h (anchor_unused hN ‹_›)
    | exact absurd (used_symm h) (anchor_unused hN ‹_›)
    | exact absurd h hu
    | exact absurd (used_symm h) hu
    | exact Or.inl h
    | exact Or.inl (used_symm h)
    | exact Or.inr h
    | exact Or.inr (used_symm h)

/-- Each nonzero label of `k` has frequency at least three. -/
theorem t5_freq (hL : Linear D) (hS : Saturated D) (hN : Normal D 1) {i j k : Coord}
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (π : Fin 6 → Fin 6) (hπ0 : ∀ a, a ≠ 0 → π a ≠ 0)
    (hπinj : ∀ a b, a ≠ 0 → b ≠ 0 → π a = π b → a = b)
    (hu : ∀ a, a ≠ 0 → ¬ Used D (i, a) (j, π a)) {z : Fin 6} (hz : z ≠ 0) :
    3 ≤ freq D (k, z) := by
  classical
  set S : Finset (Fin 6) := univ.erase 0
  set Ni := neighbors D (k, z) i
  set Nj := neighbors D (k, z) j
  have hNi : Ni.card = freq D (k, z) := card_neighbors hL (Ne.symm hik)
  have hNj : Nj.card = freq D (k, z) := card_neighbors hL (Ne.symm hjk)
  have hsub : S ⊆ Ni ∪ S.filter (fun a => π a ∈ Nj) := by
    intro a haS
    have ha : a ≠ 0 := (mem_erase.mp haS).1
    rcases cover_of_unused hS hN hi hj hk hij hik hjk ha (hπ0 a ha) hz (hu a ha) with h | h
    · exact mem_union_left _ ((mem_neighbors (Ne.symm hik)).mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨haS, (mem_neighbors (Ne.symm hjk)).mpr h⟩)
  have hfil : (S.filter (fun a => π a ∈ Nj)).card ≤ Nj.card := by
    apply card_le_card_of_injOn π
    · intro a ha
      exact (mem_filter.mp ha).2
    · intro a ha b hb he
      exact hπinj a b (mem_erase.mp (mem_filter.mp ha).1).1
        (mem_erase.mp (mem_filter.mp hb).1).1 he
  have hS5 : S.card = 5 := by simp [S]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The frequency of `(k,0)` is at most `|D| - 15`. -/
theorem t5_bound (hL : Linear D) (hS : Saturated D) (hN : Normal D 1) {i j k : Coord}
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (π : Fin 6 → Fin 6) (hπ0 : ∀ a, a ≠ 0 → π a ≠ 0)
    (hπinj : ∀ a b, a ≠ 0 → b ≠ 0 → π a = π b → a = b)
    (hu : ∀ a, a ≠ 0 → ¬ Used D (i, a) (j, π a)) : freq D (k, 0) + 15 ≤ D.card := by
  have hsum := sum_freq D k
  rw [Fin.sum_univ_succ] at hsum
  have h3 : ∑ b : Fin 5, 3 ≤ ∑ b : Fin 5, freq D (k, b.succ) :=
    sum_le_sum fun b _ => t5_freq hL hS hN hi hj hk hij hik hjk π hπ0 hπinj hu
      (Fin.succ_ne_zero b)
  simp at h3
  omega

/-! ## The clause family -/

/-- The two other nonzero coordinates of `k ∈ {1,2,3}`, ascending. -/
def oI (k : ℕ) : ℕ := if k = 1 then 2 else 1
def oJ (k : ℕ) : ℕ := if k = 3 then 2 else 3

/-- The value of a pair variable in its second coordinate. -/
def pb (p : ℕ) : ℕ := (p - 1296) % 6

def chkT5k (N k : ℕ) : List Sat.Literal → Bool
  | [.neg t, .pos p1, .pos p2, .pos p3, .pos p4, .pos p5] =>
      let q := pnum (oI k) (oJ k)
      decide (1 ≤ N - 14) && decide (N - 14 ≤ 6) && decide (t = tIdx k 0 (N - 14)) &&
        decide (p1 = pIdx q 1 (pb p1)) && decide (p2 = pIdx q 2 (pb p2)) &&
        decide (p3 = pIdx q 3 (pb p3)) && decide (p4 = pIdx q 4 (pb p4)) &&
        decide (p5 = pIdx q 5 (pb p5)) &&
        decide ([f6 (pb p1), f6 (pb p2), f6 (pb p3), f6 (pb p4), f6 (pb p5)].Nodup) &&
        decide ((0 : Fin 6) ∉ [f6 (pb p1), f6 (pb p2), f6 (pb p3), f6 (pb p4), f6 (pb p5)])
  | _ => false

def chkT5 (N : ℕ) (c : List Sat.Literal) : Bool :=
  chkT5k N 1 c || chkT5k N 2 c || chkT5k N 3 c

theorem pb_lt (p : ℕ) : pb p < 6 := Nat.mod_lt _ (by norm_num)

theorem chkT5k_sound {N k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (H : Hyp D N 1)
    {c : List Sat.Literal} (h : chkT5k N k c = true) : (val D).satisfies c := by
  unfold chkT5k at h
  split at h
  · rename_i t p1 p2 p3 p4 p5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN6⟩, ht⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, hnd⟩, hnz⟩ := h
    set q := pnum (oI k) (oJ k)
    have hoI : oI k < 4 := by unfold oI; split_ifs <;> omega
    have hoJ : oJ k < 4 := by unfold oJ; split_ifs <;> omega
    have hoIJ : oI k < oJ k := by unfold oI oJ; split_ifs <;> omega
    have hq : q < 6 := pnum_lt _ _ hoIJ hoJ
    -- the geometry of the coordinates
    have hcoords : f4 (oI k) ≠ 0 ∧ f4 (oJ k) ≠ 0 ∧ f4 k ≠ 0 ∧ f4 (oI k) ≠ f4 (oJ k) ∧
        f4 (oI k) ≠ f4 k ∧ f4 (oJ k) ≠ f4 k := by
      interval_cases k <;> decide
    obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := hcoords
    by_contra hc
    have hT : val D t := by
      by_contra hT; exact hc (lit_neg (i := t) (by simp) hT)
    have hP (p : ℕ) (hp : Sat.Literal.pos p ∈
        [Sat.Literal.neg t, .pos p1, .pos p2, .pos p3, .pos p4, .pos p5]) : ¬ val D p :=
      fun hv => hc (lit_pos hp hv)
    -- read the unused pairs
    have hU (a : ℕ) (ha : a < 6) (p : ℕ) (ep : p = pIdx q a (pb p)) (hv : ¬ val D p) :
        ¬ Used D (f4 (oI k), f6 a) (f4 (oJ k), f6 (pb p)) := by
      rw [ep, val_pair _ _ _ hq ha (pb_lt p), pI_pnum _ _ hoIJ hoJ, pJ_pnum _ _ hoIJ hoJ] at hv
      exact hv
    have u1 := hU 1 (by norm_num) p1 e1 (hP p1 (by simp))
    have u2 := hU 2 (by norm_num) p2 e2 (hP p2 (by simp))
    have u3 := hU 3 (by norm_num) p3 e3 (hP p3 (by simp))
    have u4 := hU 4 (by norm_num) p4 e4 (hP p4 (by simp))
    have u5 := hU 5 (by norm_num) p5 e5 (hP p5 (by simp))
    rw [ht, val_thr _ _ _ (by omega) (by norm_num) hN1 hN6] at hT
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_or, List.nodup_nil] at hnd hnz
    obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
    obtain ⟨z1, z2, z3, z4, z5⟩ := hnz
    clear hU hP hc e1 e2 e3 e4 e5
    generalize f6 (pb p1) = b1 at *
    generalize f6 (pb p2) = b2 at *
    generalize f6 (pb p3) = b3 at *
    generalize f6 (pb p4) = b4 at *
    generalize f6 (pb p5) = b5 at *
    let π : Fin 6 → Fin 6 := fun a =>
      if a = 1 then b1 else if a = 2 then b2 else if a = 3 then b3
      else if a = 4 then b4 else if a = 5 then b5 else 0
    have hπ0 : ∀ a, a ≠ 0 → π a ≠ 0 := by
      intro a ha
      fin_cases a <;> simp [π] at ha ⊢ <;> intro h <;> simp_all
    have hπinj : ∀ a b, a ≠ 0 → b ≠ 0 → π a = π b → a = b := by
      intro a b ha hb he
      fin_cases a <;> fin_cases b <;> simp [π] at ha hb he ⊢ <;> simp_all
    have hu : ∀ a, a ≠ 0 → ¬ Used D (f4 (oI k), a) (f4 (oJ k), π a) := by
      intro a ha
      fin_cases a
      · exact absurd rfl ha
      · exact u1
      · exact u2
      · exact u3
      · exact u4
      · exact u5
    have hb := t5_bound H.linear H.saturated H.normal hi hj hk hij hik hjk π hπ0 hπinj hu
    rw [H.card] at hb
    have e0 : f6 0 = 0 := rfl
    rw [e0] at hT
    omega
  · simp at h

theorem chkT5_sound {N : ℕ} (H : Hyp D N 1) {c : List Sat.Literal} (h : chkT5 N c = true) :
    (val D).satisfies c := by
  simp only [chkT5, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact chkT5k_sound (by norm_num) (by norm_num) H h
  · exact chkT5k_sound (by norm_num) (by norm_num) H h
  · exact chkT5k_sound (by norm_num) (by norm_num) H h

end LatinGap.Small

#print axioms LatinGap.Small.t5_bound
#print axioms LatinGap.Small.chkT5_sound
