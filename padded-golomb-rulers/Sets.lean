import Deletion

/-!
# Rulers as finite sets of integers

Gupta and O'Bryant (arXiv:2605.14229, Definition 1) call a finite set `𝒢 ⊂ ℤ`
a `g`-Golomb ruler if every positive integer `d` has at most `g` pairs
`(a,b) ∈ 𝒢 × 𝒢` with `d = b - a`, and let `G(g,n)` be the least diameter
`max 𝒢 - min 𝒢` of such a ruler with `n` marks. `GEq g n D` states `G(g,n) = D`
in exactly these terms (a set is a duplicate-free list). `GEq_iff` shows it is
equivalent to the word formulation `IsMinDiameter` used everywhere else.
-/

namespace Golomb.Sets

/-- `r(d) = #{(a,b) ∈ A × A : b - a = d}`. -/
def rep (A : List Int) (d : Int) : Nat := A.countP (fun a => A.contains (a+d))

def IsRuler (g : Nat) (A : List Int) : Prop := A.Nodup ∧ ∀ d : Int, 0 < d → rep A d ≤ g

/-- `A` has least element `m` and diameter `D`. -/
def Spans (A : List Int) (m : Int) (D : Nat) : Prop :=
  m ∈ A ∧ m + D ∈ A ∧ ∀ x ∈ A, m ≤ x ∧ x ≤ m + D

def HasDiam (A : List Int) (D : Nat) : Prop := ∃ m, Spans A m D

/-- `G(g,n) = D`. -/
def GEq (g n D : Nat) : Prop :=
  (∃ A, IsRuler g A ∧ A.length = n ∧ HasDiam A D) ∧
  ∀ A E, IsRuler g A → A.length = n → HasDiam A E → D ≤ E

/-- Positions of the marks of a word. -/
def idx (w : List Bool) : List Nat := (List.range w.length).filter (fun i => w[i]? == some true)

theorem mem_idx (w : List Bool) (i : Nat) : i ∈ idx w ↔ i < w.length ∧ w[i]? = some true := by
  simp [idx]

theorem idx_nodup (w : List Bool) : (idx w).Nodup := (List.nodup_range).filter _

private theorem aligned_count (a b : List Bool) :
    aligned true a b = (List.range a.length).countP
      (fun i => a[i]? == some true && b[i]? == some true) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => simp [aligned]
    | cons y b =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      cases x <;> cases y <;> simp [aligned, Function.comp_def, ih, Nat.add_comm]

private theorem count_range (w : List Bool) :
    w.count true = (List.range w.length).countP (fun i => w[i]? == some true) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    cases x <;> simp [Function.comp_def, ih]

theorem count_idx (w : List Bool) : w.count true = (idx w).length := by
  rw [count_range, idx, List.countP_eq_length_filter]

theorem pairs_idx (w : List Bool) (d : Nat) :
    pairs true d w = (idx w).countP (fun i => (idx w).contains (i+d)) := by
  unfold pairs
  rw [aligned_count, idx, List.countP_filter]
  apply List.countP_congr
  intro i _
  have key : (w.drop d)[i]? = w[i+d]? := by rw [List.getElem?_drop, Nat.add_comm]
  have mem : (i+d) ∈ (List.range w.length).filter (fun i => w[i]? == some true) ↔
      w[i+d]? = some true := by
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, h⟩; simpa using h
    · intro h
      refine ⟨?_, by simpa using h⟩
      apply Classical.byContradiction; intro hl
      rw [List.getElem?_eq_none (by omega)] at h; simp at h
  rw [key]
  by_cases h1 : w[i]? = some true <;> by_cases h2 : w[i+d]? = some true <;>
    simp_all [List.contains_iff_mem]

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h.1 (hf b a e ▸ hb)

/-- Two duplicate-free lists with the same members have the same counts. -/
theorem countP_same {α : Type} [BEq α] [LawfulBEq α] (a b : List α) (p : α → Bool)
    (ha : a.Nodup) (hb : b.Nodup) (same : ∀ x, x ∈ a ↔ x ∈ b) :
    a.countP p = b.countP p := by
  simp only [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset (ha.filter _) (fun x hx => by
      simp only [List.mem_filter] at hx ⊢; exact ⟨(same x).mp hx.1, hx.2⟩)
  · exact List.Nodup.length_le_of_subset (hb.filter _) (fun x hx => by
      simp only [List.mem_filter] at hx ⊢; exact ⟨(same x).mpr hx.1, hx.2⟩)

/-- `A` is the set `{m + i : w[i] is a mark}`. -/
def Encodes (w : List Bool) (A : List Int) (m : Int) : Prop :=
  A.Nodup ∧ ∀ x, x ∈ A ↔ ∃ i, i ∈ idx w ∧ x = m + i

theorem encodes_counts (w : List Bool) (A : List Int) (m : Int) (e : Encodes w A m) :
    w.count true = A.length ∧ ∀ d : Nat, rep A d = pairs true d w := by
  obtain ⟨nd, mem⟩ := e
  let B := (idx w).map (fun i : Nat => m + i)
  have inj : ∀ i j : Nat, m + (i:Int) = m + j → i = j := by intro i j h; omega
  have bnd : B.Nodup := nodup_map_inj _ inj _ (idx_nodup w)
  have same : ∀ x, x ∈ A ↔ x ∈ B := by
    intro x; rw [mem]; simp only [B, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  constructor
  · have := countP_same A B (fun _ => true) nd bnd same
    simp only [List.countP_true] at this
    rw [count_idx, this]; simp [B]
  · intro d
    unfold rep
    rw [countP_same A B _ nd bnd same, pairs_idx]
    simp only [B, List.countP_map]
    apply List.countP_congr
    intro i _
    simp only [Function.comp_def, List.contains_iff_mem, decide_eq_true_eq]
    rw [same]
    simp only [B, List.mem_map]
    constructor
    · rintro ⟨j, hj, e⟩
      have : j = i + d := by omega
      exact this ▸ hj
    · intro h; exact ⟨i+d, h, by push_cast; omega⟩

/-- A word with both endpoints marked gives a set of the same diameter. -/
theorem set_of_word (g n M : Nat) (w : List Bool) (r : Realizes g n M w) :
    ∃ A, IsRuler g A ∧ A.length = n ∧ HasDiam A M := by
  obtain ⟨len, w0, wM, cnt, ad⟩ := r
  let A := (idx w).map (fun i : Nat => (i : Int))
  have e : Encodes w A 0 := by
    refine ⟨nodup_map_inj _ (fun i j h => by omega) _ (idx_nodup w), ?_⟩
    intro x; simp only [A, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by omega⟩
  obtain ⟨c, p⟩ := encodes_counts w A 0 e
  refine ⟨A, ⟨e.1, fun d hd => ?_⟩, by omega, 0, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, d = k := ⟨d.toNat, by omega⟩
    rw [p]; exact ad k (by omega)
  · exact List.mem_map.mpr ⟨0, (mem_idx w 0).mpr ⟨by omega, w0⟩, rfl⟩
  · rw [Int.zero_add]
    exact List.mem_map.mpr ⟨M, (mem_idx w M).mpr ⟨by omega, wM⟩, rfl⟩
  · intro x hx
    simp only [A, List.mem_map, mem_idx] at hx
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hx
    omega

/-- A set with least element `m` and diameter `E` gives a word realizing `E`. -/
theorem word_of_set (g n E : Nat) (A : List Int) (m : Int)
    (r : IsRuler g A) (len : A.length = n) (s : Spans A m E) :
    ∃ w, Realizes g n E w := by
  let w : List Bool := (List.range (E+1)).map (fun i : Nat => A.contains (m + (i : Int)))
  have wl : w.length = E+1 := by simp [w]
  have get : ∀ i : Nat, i < E+1 → w[i]? = some (A.contains (m + i)) := by
    intro i hi; simp [w, hi]
  have e : Encodes w A m := by
    refine ⟨r.1, fun x => ?_⟩
    simp only [mem_idx, wl]
    constructor
    · intro hx
      obtain ⟨lo, hi⟩ := s.2.2 x hx
      refine ⟨(x - m).toNat, ⟨by omega, ?_⟩, by omega⟩
      rw [get _ (by omega)]
      simp only [Option.some.injEq, List.contains_iff_mem]
      rwa [show m + ((x - m).toNat : Int) = x by omega]
    · rintro ⟨i, ⟨hi, hw⟩, rfl⟩
      rw [get i hi] at hw
      simpa using hw
  obtain ⟨c, p⟩ := encodes_counts w A m e
  refine ⟨w, wl, ?_, ?_, by omega, ?_⟩
  · rw [get 0 (by omega)]; simpa using s.1
  · rw [get E (by omega)]; simpa using s.2.1
  · intro d hd
    rw [← p]; exact r.2 d (by omega)

/-- The set formulation of `G(g,n) = D` agrees with the word formulation. -/
theorem GEq_iff (g n D : Nat) : GEq g n D ↔ IsMinDiameter g n D := by
  constructor
  · rintro ⟨⟨A, r, len, m, s⟩, least⟩
    refine ⟨word_of_set g n D A m r len s, ?_⟩
    intro e w rw
    obtain ⟨B, rb, lb, db⟩ := set_of_word g n e w rw
    exact least B e rb lb db
  · rintro ⟨⟨w, rw⟩, least⟩
    refine ⟨set_of_word g n D w rw, ?_⟩
    rintro A E r len ⟨m, s⟩
    obtain ⟨w, rw⟩ := word_of_set g n E A m r len s
    exact least E w rw

#print axioms GEq_iff

end Golomb.Sets
