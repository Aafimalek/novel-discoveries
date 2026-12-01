import JointBranchOrderDraft
import Mathlib.Data.List.NodupEquivFin

/-!
# A verified enumerator of linear extensions

`exts k rem` lists every ordering of the list `rem` in which no entry is
preceded by something below it: it picks a minimal remaining element first and
recurses on the rest.  Recursion is structural on the fuel `k`, so the kernel
can evaluate it (`decide +kernel`).

* `mem_exts`: if `rem.length = k`, then `l ∈ exts k rem` iff `l` is a
  permutation of `rem` respecting the order.
* `nodup_exts`: no ordering is listed twice (when `rem` has no repeats).
* `natCard_ranking`: for a list `univ` containing every element once,
  `Nat.card (Ranking α n) = (exts n univ).length`.
* `jointComparisonCount_eq`: `jointComparisonCount a b` (the number of
  rankings with `a` before `b`) is the number of listed orderings in which `a`
  occurs before `b`.

Together these reduce linear-extension counts of an explicit finite poset to a
kernel computation.
-/

namespace WidthThree.LinearExtensionCount

open WidthThree

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableRel (α := α) (· < ·)]

/-- `m` is minimal among the entries of `rem`. -/
def isMinIn (rem : List α) (m : α) : Bool := rem.all fun y => !decide (y < m)

/-- All orderings of `rem` respecting the order, minimal element first. -/
def exts : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, rem => (rem.filter (isMinIn rem)).flatMap fun m => (exts k (rem.erase m)).map (m :: ·)

/-- No later entry of `l` lies below an earlier one. -/
def Respects (l : List α) : Prop := l.Pairwise fun x y => ¬ y < x

theorem mem_exts : ∀ (k : Nat) (rem : List α), rem.length = k →
    ∀ l, l ∈ exts k rem ↔ l.Perm rem ∧ Respects l
  | 0, rem, h, l => by
    have : rem = [] := List.length_eq_zero_iff.mp h
    subst this
    simp only [exts, List.mem_singleton, Respects]
    constructor
    · rintro rfl
      exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
    · rintro ⟨hp, -⟩
      exact hp.eq_nil
  | k + 1, rem, h, l => by
    simp only [exts, List.mem_flatMap, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨m, ⟨hm, hmin⟩, l', hl', rfl⟩
      have hlen : (rem.erase m).length = k := by
        rw [List.length_erase_of_mem hm]
        omega
      obtain ⟨hp, hr⟩ := (mem_exts k _ hlen l').mp hl'
      refine ⟨List.cons_perm_iff_perm_erase.mpr ⟨hm, hp⟩, List.pairwise_cons.mpr ⟨?_, hr⟩⟩
      intro y hy hlt
      have hy' : y ∈ rem := List.mem_of_mem_erase (hp.subset hy)
      have := List.all_eq_true.mp hmin y hy'
      simp [hlt] at this
    · rintro ⟨hp, hr⟩
      cases l with
      | nil =>
        have := hp.length_eq
        simp at this
        omega
      | cons m l' =>
        obtain ⟨hm, hp'⟩ := List.cons_perm_iff_perm_erase.mp hp
        obtain ⟨hmin, hr'⟩ := List.pairwise_cons.mp hr
        have hlen : (rem.erase m).length = k := by
          rw [List.length_erase_of_mem hm]
          omega
        refine ⟨m, ⟨hm, ?_⟩, l', (mem_exts k _ hlen l').mpr ⟨hp', hr'⟩, rfl⟩
        apply List.all_eq_true.mpr
        intro y hy
        by_cases hym : y = m
        · subst hym
          simp
        · have : y ∈ l' := hp'.symm.subset ((List.mem_erase_of_ne hym).mpr hy)
          simp [hmin y this]

theorem nodup_exts : ∀ (k : Nat) (rem : List α), rem.Nodup → (exts k rem).Nodup
  | 0, _, _ => List.nodup_singleton _
  | k + 1, rem, h => by
    simp only [exts]
    refine List.nodup_flatMap.mpr ⟨fun m _ => ?_, ?_⟩
    · exact (nodup_exts k _ (h.erase m)).map fun _ _ e => List.cons_injective e
    · refine (h.filter _).imp fun {a b} hab => ?_
      intro l h₁ h₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
      exact hab (List.cons.inj e).1.symm

theorem natCard_mem {β : Type*} [DecidableEq β] {L : List β} (h : L.Nodup) :
    Nat.card {l // l ∈ L} = L.length := by
  rw [← Nat.card_congr (h.getEquiv L), Nat.card_eq_fintype_card, Fintype.card_fin]

section Ranking

variable [Fintype α] {n : Nat} (univ : List α) (hn : Fintype.card α = n)
  (hlen : univ.length = n) (hnd : univ.Nodup) (hall : ∀ x, x ∈ univ)

omit [Fintype α] in
include hlen hnd hall in
theorem perm_univ_iff {l : List α} (hl : l ∈ exts n univ) :
    l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l := by
  obtain ⟨hp, -⟩ := (mem_exts n univ hlen l).mp hl
  exact ⟨hp.nodup_iff.mpr hnd, hp.length_eq.trans hlen, fun x => hp.symm.subset (hall x)⟩

/-- The ranking read off from a listed ordering: the rank is the position. -/
def toRanking (x : {l // l ∈ exts n univ}) : Ranking α n where
  rank z := ⟨x.1.idxOf z, by
    obtain ⟨-, hl, hz⟩ := perm_univ_iff univ hlen hnd hall x.2
    exact lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hz z)) hl⟩
  inj := by
    intro u v huv
    obtain ⟨-, -, hz⟩ := perm_univ_iff univ hlen hnd hall x.2
    have hu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hz u))
    have hv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hz v))
    have e : x.1.idxOf u = x.1.idxOf v := congrArg Fin.val huv
    rw [← hu, ← hv]
    simp only [e]
  mono := by
    intro u v huv
    obtain ⟨-, -, hz⟩ := perm_univ_iff univ hlen hnd hall x.2
    have hr := ((mem_exts n univ hlen x.1).mp x.2).2
    have hu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hz u))
    have hv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hz v))
    show x.1.idxOf u < x.1.idxOf v
    rcases lt_trichotomy (x.1.idxOf u) (x.1.idxOf v) with h | h | h
    · exact h
    · exact absurd (by rw [← hu, ← hv]; simp only [h]) (ne_of_lt huv)
    · have := List.pairwise_iff_getElem.mp hr _ _ (List.idxOf_lt_length_of_mem (hz v))
        (List.idxOf_lt_length_of_mem (hz u)) h
      rw [hu, hv] at this
      exact absurd huv this

include hn in
theorem toRanking_bijective : Function.Bijective (toRanking univ hlen hnd hall) := by
  constructor
  · rintro ⟨l, hl⟩ ⟨l', hl'⟩ e
    obtain ⟨nd, len, -⟩ := perm_univ_iff univ hlen hnd hall hl
    obtain ⟨-, len', hz'⟩ := perm_univ_iff univ hlen hnd hall hl'
    have key : ∀ z, l.idxOf z = l'.idxOf z := fun z =>
      congrArg Fin.val (congrArg (fun R : Ranking α n => R.rank z) e)
    apply Subtype.ext
    apply List.ext_getElem (len.trans len'.symm)
    intro i hi hi'
    have h₁ := nd.idxOf_getElem i hi
    rw [key] at h₁
    have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hz' l[i]))
    simp only [h₁] at h₂
    exact h₂.symm
  · intro R
    have bij : Function.Bijective R.rank :=
      (Fintype.bijective_iff_injective_and_card R.rank).mpr ⟨R.inj, by simp [hn]⟩
    let e := Equiv.ofBijective R.rank bij
    let l : List α := (List.finRange n).map e.symm
    have lnd : l.Nodup := (List.nodup_finRange n).map e.symm.injective
    have lall : ∀ x, x ∈ l := fun x =>
      List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩
    have hl : l ∈ exts n univ := by
      refine (mem_exts n univ hlen l).mpr ⟨(List.perm_ext_iff_of_nodup lnd hnd).mpr
        fun a => ⟨fun _ => hall a, fun _ => lall a⟩, ?_⟩
      refine List.pairwise_map.mpr ((List.pairwise_lt_finRange n).imp fun {i j} hij h => ?_)
      have := R.mono h
      have ej : R.rank (e.symm j) = j := e.apply_symm_apply j
      have ei : R.rank (e.symm i) = i := e.apply_symm_apply i
      rw [ej, ei] at this
      exact absurd hij (not_lt.mpr this.le)
    refine ⟨⟨l, hl⟩, Ranking.eq_of_rank_eq fun x => Fin.ext ?_⟩
    show l.idxOf x = (R.rank x).val
    have hk : (R.rank x).val < l.length := by
      simp only [l, List.length_map, List.length_finRange]
      exact (R.rank x).isLt
    have hx : l[(R.rank x).val] = x := by
      simp only [l, List.getElem_map, List.getElem_finRange]
      exact e.symm_apply_apply x
    have := lnd.idxOf_getElem _ hk
    rw [hx] at this
    exact this

include hn hlen hnd hall in
/-- **Verified count of linear extensions.** -/
theorem natCard_ranking : Nat.card (Ranking α n) = (exts n univ).length := by
  rw [← Nat.card_eq_of_bijective _ (toRanking_bijective univ hn hlen hnd hall)]
  exact natCard_mem (nodup_exts n univ hnd)

include hn hlen hnd hall in
/-- **Verified comparison count**: rankings with `a` before `b` correspond to
listed orderings in which `a` occurs before `b`. -/
theorem jointComparisonCount_eq (a b : α) :
    jointComparisonCount (n := n) a b =
      ((exts n univ).filter fun l => decide (l.idxOf a < l.idxOf b)).length := by
  let e := Equiv.ofBijective _ (toRanking_bijective univ hn hlen hnd hall)
  unfold jointComparisonCount
  rw [← natCard_mem ((nodup_exts n univ hnd).filter _)]
  refine (Nat.card_congr (e.subtypeEquiv fun x => Iff.rfl)).symm.trans ?_
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ exts n univ)
    fun l => l.idxOf a < l.idxOf b).trans (Equiv.subtypeEquivRight fun l => ?_))
  simp [List.mem_filter]

end Ranking

#print axioms mem_exts
#print axioms nodup_exts
#print axioms natCard_mem
#print axioms toRanking_bijective
#print axioms natCard_ranking
#print axioms jointComparisonCount_eq

end WidthThree.LinearExtensionCount
