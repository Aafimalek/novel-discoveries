import Order17BaseAssertions
import RawAssertions

open Std.Sat
open CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

inductive Input where
  | arc (u v : Fin 17)
  | flag (j : Fin 12)
  | degree (eq incoming : Bool) (v : Fin 17) (k : Nat) (sign : Bool)
  | extra (u v : Fin 17) (k : Nat) (sign : Bool)
  deriving DecidableEq

def rawOps : BaseOps (Signal Input) where
  arc := fun u v => atom (Input.arc u v)
  flag := fun j => atom (Input.flag j)
  neg := neg
  any := disj
  all := conj
  bothEqual := iffGate
  implies := fun x y => disj [neg x,y]
  atLeast := pb .ge
  atMost := pb .le
  exactly := pb .eq

def baseCNF (s : Nat) (row : CaseRow) : CNF Nat := compile (baseAssertions rawOps s row)

def degreeTest (B : Fin 17 → Fin 17 → Bool) (eq incoming : Bool) (v : Fin 17) (k : Nat) :=
  let d := if incoming then inD B v else outD B v
  if eq then decide (d = (k : ℤ)) else decide ((k : ℤ) ≤ d)

def graphInput (B : Fin 17 → Fin 17 → Bool) : Input → Bool
  | .arc u v => B u v
  | .flag j => (graphOps B).flag j
  | .degree eq incoming v k sign => degreeTest B eq incoming v k == sign
  | .extra u v k sign => decide ((k : ℤ) ≤ r B u v) == sign

theorem map_rel {xs : List ι} {R : α → β → Prop} (f : ι → α) (g : ι → β)
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs hxs => exact .cons (h x) hxs

theorem append_rel {R : α → β → Prop} {xs ys zs ws}
    (h : List.Forall₂ R xs ys) (ht : List.Forall₂ R zs ws) : List.Forall₂ R (xs ++ zs) (ys ++ ws) := by
  induction h with
  | nil => exact ht
  | cons he _ ih => exact .cons he ih

theorem flat_rel {xs : List ι} {R : α → β → Prop} (f : ι → List α) (g : ι → List β)
    (h : ∀ i, List.Forall₂ R (f i) (g i)) : List.Forall₂ R (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs hxs => exact append_rel (h x) hxs

theorem ofFn_rel {n : Nat} {R : α → β → Prop} (f : Fin n → α) (g : Fin n → β)
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  exact map_rel f g h

abbrev Agrees (B : Fin 17 → Fin 17 → Bool) (x : Signal Input) (v : Bool) :=
  Result (represents v) x (graphInput B)

theorem arc_rel (B) (i j) : Agrees B (rawOps.arc i j) ((graphOps B).arc i j) :=
  atom_correct (graphInput B) (.arc i j)

theorem flag_rel (B) (j) : Agrees B (rawOps.flag j) ((graphOps B).flag j) :=
  atom_correct (graphInput B) (.flag j)

theorem pin_rel {B x v} (h : Agrees B x v) (b : Bool) :
    Agrees B (pin rawOps x b) (pin (graphOps B) v b) := by
  cases b
  · exact neg_correct h
  · exact h

theorem implies_rel {B x y u v} (hx : Agrees B x u) (hy : Agrees B y v) :
    Agrees B (rawOps.implies x y) ((graphOps B).implies u v) := by
  have hr := disj_correct (.cons (neg_correct hx) (.cons hy .nil))
  simpa only [List.any_cons,List.any_nil,id_eq,Bool.or_false] using hr

theorem and_rel {B xs vs} (h : List.Forall₂ (Agrees B) xs vs) :
    Agrees B (rawOps.all xs) ((graphOps B).all vs) := conj_correct h

theorem or_rel {B xs vs} (h : List.Forall₂ (Agrees B) xs vs) :
    Agrees B (rawOps.any xs) ((graphOps B).any vs) := disj_correct h

theorem eq_rel {B x y u v} (hx : Agrees B x u) (hy : Agrees B y v) :
    Agrees B (rawOps.bothEqual x y) ((graphOps B).bothEqual u v) := iff_correct hx hy

theorem ge_rel {B xs vs} (k) (h : List.Forall₂ (Agrees B) xs vs) :
    Agrees B (rawOps.atLeast k xs) ((graphOps B).atLeast k vs) := pb_correct h .ge k

theorem le_rel {B xs vs} (k) (h : List.Forall₂ (Agrees B) xs vs) :
    Agrees B (rawOps.atMost k xs) ((graphOps B).atMost k vs) := pb_correct h .le k

theorem exact_rel {B xs vs} (k) (h : List.Forall₂ (Agrees B) xs vs) :
    Agrees B (rawOps.exactly k xs) ((graphOps B).exactly k vs) := pb_correct h .eq k

theorem neg_rel {B x v} (h : Agrees B x v) :
    Agrees B (rawOps.neg x) ((graphOps B).neg v) := neg_correct h

macro "relateBaseOps" : tactic => `(tactic|
  with_reducible repeat' first
    | exact arc_rel _ _ _
    | exact flag_rel _ _
    | apply append_rel
    | apply flat_rel; intro i
    | apply map_rel; intro i
    | apply ofFn_rel; intro i
    | apply List.Forall₂.cons
    | exact List.Forall₂.nil
    | apply and_rel
    | apply or_rel
    | apply exact_rel
    | apply ge_rel
    | apply le_rel
    | apply implies_rel
    | apply eq_rel
    | apply pin_rel
    | apply neg_rel)

set_option maxHeartbeats 1000000 in
theorem formula_rel (B : Fin 17 → Fin 17 → Bool) (s : Nat) (row : CaseRow) :
    List.Forall₂ (Agrees B) (baseAssertions rawOps s row) (baseAssertions (graphOps B) s row) := by
  unfold baseAssertions
  refine append_rel (append_rel (append_rel (append_rel (append_rel (append_rel ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · apply flat_rel
    rintro ⟨i,j⟩
    unfold basePair
    relateBaseOps

  · apply flat_rel
    intro i
    unfold nearAssertions totalFive inList outList
    by_cases h : (anchorNeighbor i).val ≤ s <;> simp only [h,if_true,if_false] <;> relateBaseOps
  · apply flat_rel
    intro j
    unfold farAssertions totalFive inList outList
    relateBaseOps
  · apply flat_rel
    intro v
    unfold anchorPins
    relateBaseOps
  · relateBaseOps
  · apply flat_rel
    intro i
    unfold insidePins
    relateBaseOps
  · apply flat_rel
    intro j
    unfold columnPins
    apply append_rel
    · apply map_rel
      intro i
      by_cases h : (anchorNeighbor i).val ≤ s <;> simp only [h,if_true,if_false] <;> relateBaseOps
    · by_cases hj : j.val > 0
      · simp only [hj,dif_pos,if_true]
        by_cases same : maskAt row ⟨j.val-1, by omega⟩ = maskAt row j <;>
          simp only [true_and,same,if_true,if_false,outList] <;> relateBaseOps
      · simp only [hj,dif_neg,if_false]
        exact .nil

theorem baseCNF_sat {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) : ∃ a, (baseCNF s row).Sat a :=
  compile_sat (formula_rel B s row) (baseAssertions_true h hs p hd)

theorem order17_baseCNF {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (s idx : Nat) (row : CaseRow), (s = 1 ∨ s = 2) ∧ (table s)[idx]? = some row ∧
      ∃ a, (baseCNF s row).Sat a := by
  obtain ⟨s,idx,row,B,hs,hr,hB,hdeg,hp⟩ := order17_pinned_row A h hn hd
  exact ⟨s,idx,row,hs,hr,baseCNF_sat hB hs hp hdeg⟩

#print axioms order17_baseCNF

end DegreeFiveOClique.Census
