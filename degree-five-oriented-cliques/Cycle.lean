import Bridge

open scoped BigOperators
open Finset Equiv
namespace DegreeFiveOClique

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Bool)

lemma path_nn (x y z : V) :
    0 ≤ a A x z * a A z y + a A y z * a A z x :=
  add_nonneg (mul_nonneg (a_nonneg A ..) (a_nonneg A ..))
     (mul_nonneg (a_nonneg A ..) (a_nonneg A ..))

lemma path_pos {x y z : V} (e : A x z = true) (f : A z y = true) :
    1 ≤ a A x z * a A z y + a A y z * a A z x := by
  rw [a_true A e, a_true A f]
  have h := mul_nonneg (a_nonneg A y z) (a_nonneg A z x)
  omega

lemma short_free {X : Type*} (S : Perm X) (v : X → V)
    (hi : Function.Injective v) (hA : Oclique A)
    (hr : ∀ x y, r A x y = req x y) (arc : ∀ x, A (v x) (v (S x)) = true) :
    ∀ x n, 0 < n → n < 5 → (S ^ n) x ≠ x := by
  intro x n hn hN e
  have d1 (x : X) : S x ≠ x := by
    intro h
    have H := arc x
    rw [h, hA.1] at H
    contradiction
  have d2 (x : X) : S (S x) ≠ x := by
    intro e
    have h := arc (S x)
    rw [e, hA.2.1 _ _ (arc x)] at h
    contradiction
  interval_cases n
  · exact d1 x (by simpa using e)
  · exact d2 x (by simpa [pow_two, Perm.mul_apply] using e)
  · have e : S (S (S x)) = x := by simpa [pow_succ', Perm.mul_apply] using e
    have hx : v x ≠ v (S (S x)) := fun h => d2 x (hi h.symm)
    have H := hr (v x) (v (S (S x)))
    rw [r,req,if_neg hx] at H
    have hpath := single_le_sum (fun z (_ : z ∈ (univ : Finset V)) => path_nn A (v x) (v (S (S x))) z)
      (mem_univ (v (S x)))
    have hp := path_pos A (arc x) (arc (S x))
    have he := arc (S (S x))
    rw [e] at he
    rw [a_true A he] at H
    have hd := a_nonneg A (v x) (v (S (S x)))
    omega
  · have e : S (S (S (S x))) = x := by simpa [pow_succ', Perm.mul_apply] using e
    have hx : v x ≠ v (S (S x)) := fun h => d2 x (hi h.symm)
    have hd : v (S x) ≠ v (S (S (S x))) := fun h => d2 x ((S.injective (hi h)).symm)
    let u := v x
    let w := v (S (S x))
    let z := v (S x)
    let z' := v (S (S (S x)))
    let g (m : V) := a A u m * a A m w + a A w m * a A m u
    have h1 : 1 ≤ g z := path_pos A (arc x) (arc (S x))
    have h2 : 1 ≤ g z' := by
      have he := arc (S (S (S x))); rw [e] at he
      have H := path_pos A (arc (S (S x))) he
      simpa [g,u,w,z',add_comm] using H
    have hle : g z ≤ ∑ m ∈ (univ : Finset V).erase z', g m :=
      single_le_sum (fun m _ => path_nn A u w m) (mem_erase.mpr ⟨hd,mem_univ _⟩)
    have htot := sum_erase_add (s := (univ : Finset V)) (f := g) (mem_univ z')
    have H := hr u w
    change a A u w + a A w u + (∑ m, g m) = req u w at H
    rw [req, if_neg hx] at H
    have ha := a_nonneg A u w
    have hb := a_nonneg A w u
    omega

noncomputable section

theorem orbit_size {X : Type*} [Fintype X] [DecidableEq X] (S : Perm X)
    (hcard : Fintype.card X = 9)
    (hfree : ∀ x n, 0 < n → n < 5 → (S ^ n) x ≠ x) :
    ∀ x, (S.cycleOf x).support.card = 9 := by
  have hfix (x : X) : S x ≠ x := by simpa using hfree x 1 (by decide) (by decide)
  have ge5 (x : X) : 5 ≤ (S.cycleOf x).support.card := by
    by_contra hn
    have hp := Perm.pow_mod_card_support_cycleOf_self_apply S (S.cycleOf x).support.card x
    simp only [Nat.mod_self,pow_zero,Perm.one_apply] at hp
    have hpos : 0 < (S.cycleOf x).support.card :=
      card_pos.mpr ((Perm.support_cycleOf_nonempty).mpr (hfix x))
    exact hfree x _ hpos (by omega) hp.symm
  intro x
  let s := (S.cycleOf x).support
  have hfull : s = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy0 : y ∈ s
    · exact hy0
    exfalso
    have hd : Disjoint s (S.cycleOf y).support := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      have hz1 := (Perm.mem_support_cycleOf_iff' (hfix x)).mp hz
      have hz2 := (Perm.mem_support_cycleOf_iff' (hfix y)).mp hz'
      exact hy0 ((Perm.mem_support_cycleOf_iff' (hfix x)).mpr (hz1.trans hz2.symm))
    have hc := card_le_univ (s ∪ (S.cycleOf y).support)
    rw [card_union_of_disjoint hd,hcard] at hc
    have hx := ge5 x
    have hy := ge5 y
    change 5 ≤ s.card at hx
    omega
  change s.card = 9
  rw [hfull,card_univ,hcard]

def orbitLabel {X : Type*} [Fintype X] [DecidableEq X] (S : Perm X) (x : X)
    (hfix : S x ≠ x) (hs : (S.cycleOf x).support.card = 9)
    (hcard : Fintype.card X = 9) : Fin 9 ≃ X := by
  apply Equiv.ofBijective (fun i : Fin 9 => (S ^ i.val) x)
  constructor
  · intro i j h
    apply Fin.ext
    have hh : (S ^ (i.val : ℤ)) x = (S ^ (j.val : ℤ)) x := by simpa using h
    rw [Perm.zpow_eq_zpow_on_iff S hfix,hs] at hh
    exact_mod_cast (show (i.val : ℤ) = j.val by omega)
  · intro y
    have hu : (S.cycleOf x).support = univ :=
      eq_univ_of_card _ (hs.trans hcard.symm)
    have hsame : S.SameCycle x y := (Perm.mem_support_cycleOf_iff' hfix).mp
      (by rw [hu]; exact mem_univ _)
    obtain ⟨i,hi,he⟩ := hsame.exists_pow_eq_of_mem_support (Perm.mem_support.mpr hfix)
    exact ⟨⟨i, by rwa [hs] at hi⟩,he⟩

lemma orbitLabel_next {X : Type*} [Fintype X] [DecidableEq X] (S : Perm X) (x : X)
    (hf : S x ≠ x) (hs : (S.cycleOf x).support.card = 9) (hc : Fintype.card X = 9)
    (i : Fin 9) :
    orbitLabel S x hf hs hc (i+1) = S (orbitLabel S x hf hs hc i) := by
  change (S ^ (i+1).val) x = S ((S ^ i.val) x)
  rw [Fin.val_add]
  have h := Perm.pow_mod_card_support_cycleOf_self_apply S (i.val+1) x
  rw [hs] at h
  change (S ^ ((i.val+1)%9)) x = _
  rw [h,pow_succ',Perm.mul_apply]

end
end DegreeFiveOClique
