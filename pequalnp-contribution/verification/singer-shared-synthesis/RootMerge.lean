import Init

/-!
# Root-merge lemmas for the witness-aware Singer restriction game

Kernel-checked ingredients of `witness-merge-proof.md`.

* `star_root_split`: a read-once monotone formula whose root is `and a b` and whose
  true pairs contain every edge of a star (centre `x`, leaves `Y`), with no other
  variables, has one child equal to the centre variable and the other child equal to
  the disjunction of the leaves.
* `witness_compatible`: consequently, if the two children respectively reject two
  assignments `τ₂` and `τ₁`, the star is compatible with them.
* `potential_budget`: the abstract induction that turns a potential decreasing by at
  least one per charged move, and bounded below by a terminal worth, into a budget.

The graph-minor simulation that supplies the hypotheses of `potential_budget` is
written mathematics (see `peeling-proof.md` and `witness-merge-proof.md`).
-/

namespace SingerCircuit

/-- Monotone fan-in-two formulas over variables indexed by `Nat`. -/
inductive Fm where
  | var (i : Nat)
  | and (a b : Fm)
  | or (a b : Fm)

namespace Fm

def eval : Fm → (Nat → Bool) → Bool
  | var i, σ => σ i
  | and a b, σ => eval a σ && eval b σ
  | or a b, σ => eval a σ || eval b σ

def Occurs : Fm → Nat → Prop
  | var i, j => i = j
  | and a b, j => Occurs a j ∨ Occurs b j
  | or a b, j => Occurs a j ∨ Occurs b j

/-- Every variable occurs at most once: the two children of each gate have disjoint
variable sets. -/
def ReadOnce : Fm → Prop
  | var _ => True
  | and a b => ReadOnce a ∧ ReadOnce b ∧ ∀ j, Occurs a j → ¬ Occurs b j
  | or a b => ReadOnce a ∧ ReadOnce b ∧ ∀ j, Occurs a j → ¬ Occurs b j

/-- The all-false assignment. -/
def zero : Nat → Bool := fun _ => false

/-- The assignment with exactly `j` true. -/
def single (j : Nat) : Nat → Bool := fun i => decide (i = j)

/-- The assignment with exactly `j` and `k` true. -/
def pair (j k : Nat) : Nat → Bool := fun i => decide (i = j) || decide (i = k)

theorem eval_congr (φ : Fm) (σ τ : Nat → Bool)
    (h : ∀ j, Occurs φ j → σ j = τ j) : eval φ σ = eval φ τ := by
  induction φ with
  | var i => exact h i rfl
  | and a b iha ihb =>
    simp only [eval]
    rw [iha (fun j hj => h j (Or.inl hj)), ihb (fun j hj => h j (Or.inr hj))]
  | or a b iha ihb =>
    simp only [eval]
    rw [iha (fun j hj => h j (Or.inl hj)), ihb (fun j hj => h j (Or.inr hj))]

theorem eval_zero (φ : Fm) : eval φ zero = false := by
  induction φ with
  | var i => rfl
  | and a b iha ihb => simp [eval, iha]
  | or a b iha ihb => simp [eval, iha, ihb]

theorem exists_occurs (φ : Fm) : ∃ j, Occurs φ j := by
  induction φ with
  | var i => exact ⟨i, rfl⟩
  | and a b iha _ => obtain ⟨j, hj⟩ := iha; exact ⟨j, Or.inl hj⟩
  | or a b iha _ => obtain ⟨j, hj⟩ := iha; exact ⟨j, Or.inl hj⟩

/-- A formula is false on any assignment that is false on all of its variables. -/
theorem eval_off (φ : Fm) (σ : Nat → Bool) (h : ∀ j, Occurs φ j → σ j = false) :
    eval φ σ = false := by
  rw [eval_congr φ σ zero h]
  exact eval_zero φ

/-- A read-once formula all of whose variables equal `x` is the variable `x`. -/
theorem only_var (φ : Fm) (x : Nat) (ro : ReadOnce φ)
    (h : ∀ j, Occurs φ j → j = x) : ∀ σ, eval φ σ = σ x := by
  cases φ with
  | var i => intro σ; simp [eval, h i rfl]
  | and a b =>
    obtain ⟨_, _, dis⟩ := ro
    obtain ⟨j, hj⟩ := exists_occurs a
    obtain ⟨k, hk⟩ := exists_occurs b
    have ej := h j (Or.inl hj)
    have ek := h k (Or.inr hk)
    subst ej; subst ek
    exact False.elim (dis _ hj hk)
  | or a b =>
    obtain ⟨_, _, dis⟩ := ro
    obtain ⟨j, hj⟩ := exists_occurs a
    obtain ⟨k, hk⟩ := exists_occurs b
    have ej := h j (Or.inl hj)
    have ek := h k (Or.inr hk)
    subst ej; subst ek
    exact False.elim (dis _ hj hk)

/-- A read-once formula accepting every singleton of its variables is their
disjunction. -/
theorem or_char (φ : Fm) (ro : ReadOnce φ)
    (hs : ∀ j, Occurs φ j → eval φ (single j) = true) :
    ∀ σ, eval φ σ = true ↔ ∃ j, Occurs φ j ∧ σ j = true := by
  induction φ with
  | var i =>
    intro σ
    constructor
    · intro e; exact ⟨i, rfl, e⟩
    · rintro ⟨j, hj, e⟩; simp only [Occurs] at hj; subst hj; exact e
  | and a b _ _ =>
    obtain ⟨_, _, dis⟩ := ro
    obtain ⟨j, hj⟩ := exists_occurs a
    have hb : eval b (single j) = false :=
      eval_off b _ (fun k hk => by
        have hne : k ≠ j := fun e => dis j hj (e ▸ hk)
        simp [single, hne])
    have := hs j (Or.inl hj)
    simp [eval, hb] at this
  | or a b iha ihb =>
    obtain ⟨roa, rob, dis⟩ := ro
    have sa : ∀ j, Occurs a j → eval a (single j) = true := by
      intro j hj
      have hb : eval b (single j) = false :=
        eval_off b _ (fun k hk => by
          have hne : k ≠ j := fun e => dis j hj (e ▸ hk)
          simp [single, hne])
      have := hs j (Or.inl hj)
      simpa [eval, hb] using this
    have sb : ∀ j, Occurs b j → eval b (single j) = true := by
      intro j hj
      have ha : eval a (single j) = false :=
        eval_off a _ (fun k hk => by
          have hne : k ≠ j := fun e => dis k hk (e ▸ hj)
          simp [single, hne])
      have := hs j (Or.inr hj)
      simpa [eval, ha] using this
    intro σ
    have ca := iha roa sa σ
    have cb := ihb rob sb σ
    simp only [eval, Bool.or_eq_true, Occurs]
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj, e⟩ := ca.mp h; exact ⟨j, Or.inl hj, e⟩
      · obtain ⟨j, hj, e⟩ := cb.mp h; exact ⟨j, Or.inr hj, e⟩
    · rintro ⟨j, hj | hj, e⟩
      · exact Or.inl (ca.mpr ⟨j, hj, e⟩)
      · exact Or.inr (cb.mpr ⟨j, hj, e⟩)

/-- One orientation of the root split: the centre lies in the left child. -/
theorem split_left (a b : Fm) (x : Nat) (Y : Nat → Prop)
    (roa : ReadOnce a) (rob : ReadOnce b) (dis : ∀ j, Occurs a j → ¬ Occurs b j)
    (occ : ∀ j, (Occurs a j ∨ Occurs b j) ↔ (j = x ∨ Y j))
    (hx : ¬ Y x) (xa : Occurs a x)
    (edge : ∀ y, Y y → (eval a (pair x y) && eval b (pair x y)) = true) :
    (∀ σ, eval a σ = σ x) ∧
      (∀ σ, eval b σ = true ↔ ∃ y, Y y ∧ σ y = true) := by
  -- every leaf lies in the right child
  have leaf_b : ∀ y, Y y → Occurs b y := by
    intro y hy
    rcases (occ y).mpr (Or.inr hy) with ha | hb
    · exfalso
      have hb0 : eval b (pair x y) = false :=
        eval_off b _ (fun k hk => by
          have h1 : k ≠ x := fun e => dis x xa (e ▸ hk)
          have h2 : k ≠ y := fun e => dis y ha (e ▸ hk)
          simp [pair, h1, h2])
      have := edge y hy
      simp [hb0] at this
    · exact hb
  have a_only : ∀ j, Occurs a j → j = x := by
    intro j hj
    rcases (occ j).mp (Or.inl hj) with e | hy
    · exact e
    · exact False.elim (dis j hj (leaf_b j hy))
  have b_only : ∀ j, Occurs b j → Y j := by
    intro j hj
    rcases (occ j).mp (Or.inr hj) with e | hy
    · subst e; exact False.elim (dis _ xa hj)
    · exact hy
  have evA := only_var a x roa a_only
  refine ⟨evA, ?_⟩
  have sb : ∀ j, Occurs b j → eval b (single j) = true := by
    intro j hj
    have hy := b_only j hj
    have hxj : x ≠ j := fun e => hx (e ▸ hy)
    have same : eval b (single j) = eval b (pair x j) :=
      eval_congr b _ _ (fun k hk => by
        have hkx : k ≠ x := fun e => dis x xa (e ▸ hk)
        simp [single, pair, hkx])
    rw [same]
    have := edge j hy
    simp [Bool.and_eq_true] at this
    exact this.2
  intro σ
  rw [or_char b rob sb σ]
  constructor
  · rintro ⟨j, hj, e⟩; exact ⟨j, b_only j hj, e⟩
  · rintro ⟨j, hj, e⟩; exact ⟨j, leaf_b j hj, e⟩

/-- **Root split.** A read-once formula `and a b` whose variables are exactly a centre
`x` and leaves `Y`, and which accepts every centre-leaf pair, has one child equal to the
centre variable and the other equal to the disjunction of the leaves. -/
theorem star_root_split (a b : Fm) (x : Nat) (Y : Nat → Prop)
    (ro : ReadOnce (and a b))
    (occ : ∀ j, Occurs (and a b) j ↔ (j = x ∨ Y j))
    (hx : ¬ Y x)
    (edge : ∀ y, Y y → eval (and a b) (pair x y) = true) :
    ((∀ σ, eval a σ = σ x) ∧ (∀ σ, eval b σ = true ↔ ∃ y, Y y ∧ σ y = true)) ∨
    ((∀ σ, eval b σ = σ x) ∧ (∀ σ, eval a σ = true ↔ ∃ y, Y y ∧ σ y = true)) := by
  obtain ⟨roa, rob, dis⟩ := ro
  have occ' : ∀ j, (Occurs a j ∨ Occurs b j) ↔ (j = x ∨ Y j) :=
    fun j => by simpa only [Occurs] using occ j
  have edge' : ∀ y, Y y → (eval a (pair x y) && eval b (pair x y)) = true :=
    fun y hy => by simpa only [eval] using edge y hy
  rcases (occ' x).mpr (Or.inl rfl) with xa | xb
  · exact Or.inl (split_left a b x Y roa rob dis occ' hx xa edge')
  · refine Or.inr (split_left b a x Y rob roa
      (fun j hb ha => dis j ha hb)
      (fun j => Or.comm.trans (occ' j)) hx xb
      (fun y hy => by rw [Bool.and_comm]; exact edge' y hy))

/-- **Witness compatibility.** If, in the situation of `star_root_split`, the left child
rejects `τ₂` and the right child rejects `τ₁`, then either the centre is false in `τ₂`
and every leaf is false in `τ₁`, or the centre is false in `τ₁` and every leaf is false
in `τ₂`. -/
theorem witness_compatible (a b : Fm) (x : Nat) (Y : Nat → Prop)
    (ro : ReadOnce (and a b))
    (occ : ∀ j, Occurs (and a b) j ↔ (j = x ∨ Y j))
    (hx : ¬ Y x)
    (edge : ∀ y, Y y → eval (and a b) (pair x y) = true)
    (τ₁ τ₂ : Nat → Bool) (rej₂ : eval a τ₂ = false) (rej₁ : eval b τ₁ = false) :
    (τ₂ x = false ∧ ∀ y, Y y → τ₁ y = false) ∨
    (τ₁ x = false ∧ ∀ y, Y y → τ₂ y = false) := by
  rcases star_root_split a b x Y ro occ hx edge with ⟨ea, eb⟩ | ⟨eb, ea⟩
  · left
    refine ⟨by rw [← ea τ₂]; exact rej₂, fun y hy => ?_⟩
    cases h : τ₁ y
    · rfl
    · have := (eb τ₁).mpr ⟨y, hy, h⟩; rw [rej₁] at this; exact absurd this (by decide)
  · right
    refine ⟨by rw [← eb τ₁]; exact rej₁, fun y hy => ?_⟩
    cases h : τ₂ y
    · rfl
    · have := (ea τ₂).mpr ⟨y, hy, h⟩; rw [rej₂] at this; exact absurd this (by decide)

/-- Monotonicity of formula evaluation. -/
theorem eval_mono (φ : Fm) (σ τ : Nat → Bool) (le : ∀ j, σ j = true → τ j = true) :
    eval φ σ = true → eval φ τ = true := by
  induction φ with
  | var i => exact le i
  | and a b iha ihb =>
    simp only [eval, Bool.and_eq_true]
    exact fun ⟨x, y⟩ => ⟨iha x, ihb y⟩
  | or a b iha ihb =>
    simp only [eval, Bool.or_eq_true]
    rintro (x | x)
    · exact Or.inl (iha x)
    · exact Or.inr (ihb x)

open Classical in
/-- Plug the interface bit `hv := OR of S` into an assignment. -/
noncomputable def plug (hv : Nat) (S : Nat → Prop) (σ : Nat → Bool) : Nat → Bool :=
  fun i => if i = hv then (if ∃ x, S x ∧ σ x = true then true else false) else σ i

theorem plug_ne (hv : Nat) (S : Nat → Prop) (σ : Nat → Bool) (i : Nat) (h : i ≠ hv) :
    plug hv S σ i = σ i := by
  simp [plug, h]

theorem plug_hv (hv : Nat) (S : Nat → Prop) (σ : Nat → Bool) (x : Nat) (hx : S x)
    (on : σ x = true) : plug hv S σ hv = true := by
  have : ∃ x, S x ∧ σ x = true := ⟨x, hx, on⟩
  simp [plug, this]

/-- **One-fanout witness conditions.** In a one-fanout conjunction `and e1 e2` whose
interface bit `hv` carries `OR S`, suppose `e2` is read-once on `hv` and `A2` and accepts
each of its singletons, `e1` accepts each singleton of `A1` and each pair `{hv, c}` with
`c ∈ C`. If `e2` rejects `σ` and `e1` rejects `ρ` (after plugging in the interface bit),
then `σ` avoids `A2 ∪ S`, `ρ` avoids `A1`, and `ρ` does not meet both `S` and `C`. -/
theorem one_fanout_witness (e1 e2 : Fm) (hv : Nat) (S A1 C A2 : Nat → Prop)
    (ro2 : ReadOnce e2)
    (occ2 : ∀ j, Occurs e2 j ↔ (j = hv ∨ A2 j))
    (single2 : ∀ j, Occurs e2 j → eval e2 (single j) = true)
    (a1 : ∀ u, A1 u → eval e1 (single u) = true)
    (c1 : ∀ c, C c → eval e1 (pair hv c) = true)
    (nA1 : ∀ j, A1 j → j ≠ hv) (nA2 : ∀ j, A2 j → j ≠ hv) (nC : ∀ j, C j → j ≠ hv)
    (σ ρ : Nat → Bool)
    (rejσ : eval e2 (plug hv S σ) = false) (rejρ : eval e1 (plug hv S ρ) = false) :
    (∀ j, A2 j → σ j = false) ∧ (∀ x, S x → σ x = false) ∧
      (∀ u, A1 u → ρ u = false) ∧
      ¬ ((∃ x, S x ∧ ρ x = true) ∧ (∃ c, C c ∧ ρ c = true)) := by
  have orE := or_char e2 ro2 single2 (plug hv S σ)
  refine ⟨fun j hj => ?_, fun x hx => ?_, fun u hu => ?_, ?_⟩
  · cases e : σ j
    · rfl
    · have : eval e2 (plug hv S σ) = true :=
        orE.mpr ⟨j, (occ2 j).mpr (Or.inr hj), by rw [plug_ne _ _ _ _ (nA2 j hj)]; exact e⟩
      rw [rejσ] at this; exact absurd this (by decide)
  · cases e : σ x
    · rfl
    · have : eval e2 (plug hv S σ) = true :=
        orE.mpr ⟨hv, (occ2 hv).mpr (Or.inl rfl), plug_hv hv S σ x hx e⟩
      rw [rejσ] at this; exact absurd this (by decide)
  · cases e : ρ u
    · rfl
    · have : eval e1 (plug hv S ρ) = true :=
        eval_mono e1 (single u) _ (fun i hi => by
          have : i = u := by simpa [single] using hi
          subst this; rw [plug_ne _ _ _ _ (nA1 i hu)]; exact e) (a1 u hu)
      rw [rejρ] at this; exact absurd this (by decide)
  · rintro ⟨⟨x, hx, ex⟩, ⟨c, hc, ec⟩⟩
    have : eval e1 (plug hv S ρ) = true :=
      eval_mono e1 (pair hv c) _ (fun i hi => by
        simp only [pair, Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with h | h
        · subst h; exact plug_hv i S ρ x hx ex
        · subst h; rw [plug_ne _ _ _ _ (nC i hc)]; exact ec) (c1 c hc)
    rw [rejρ] at this; exact absurd this (by decide)

/-- A conjunction rejects every assignment that is false on all variables of its right
child. In particular no true pair of `and a b` lies outside the variables of `b`. -/
theorem and_rejects_off (a b : Fm) (σ : Nat → Bool) (off : ∀ j, Occurs b j → σ j = false) :
    eval (and a b) σ = false := by
  simp [eval, eval_off b σ off]

end Fm

inductive Play {S : Type} (step : S → S → Prop) : Nat → S → S → Prop where
  | done (s : S) : Play step 0 s s
  | more {n s t u} : step s t → Play step n t u → Play step (n + 1) s u

/-- **Potential budget.** If a potential `P` realised at a state is at least the worth of
every terminal state it realises, and each non-terminal state realised with potential
`P` has a move to a state realised with potential at most `P - 1`, then from a state
realised with potential `q` some play reaches a terminal state `t` in `k` moves with
`k + worth t ≤ q`. -/
theorem potential_budget {S : Type} (terminal : S → Prop) (worth : S → Nat)
    (step : S → S → Prop) (models : Nat → S → Prop)
    (atEnd : ∀ q s, models q s → terminal s → worth s ≤ q)
    (peel : ∀ q s, models q s → ¬ terminal s →
      ∃ t q', step s t ∧ q' + 1 ≤ q ∧ models q' t)
    (q : Nat) (s : S) (realized : models q s) :
    ∃ k t, Play step k s t ∧ terminal t ∧ k + worth t ≤ q := by
  induction q using Nat.strongRecOn generalizing s with
  | ind q ih =>
    classical
    by_cases hs : terminal s
    · exact ⟨0, s, Play.done s, hs, by have := atEnd q s realized hs; omega⟩
    · obtain ⟨t, q', st, lt, mt⟩ := peel q s realized hs
      obtain ⟨k, u, pl, hu, bound⟩ := ih q' (by omega) t mt
      exact ⟨k + 1, u, Play.more st pl, hu, by omega⟩

#print axioms Fm.or_char
#print axioms Fm.star_root_split
#print axioms Fm.witness_compatible
#print axioms potential_budget
#print axioms Fm.eval_mono
#print axioms Fm.one_fanout_witness
#print axioms Fm.and_rejects_off

end SingerCircuit
