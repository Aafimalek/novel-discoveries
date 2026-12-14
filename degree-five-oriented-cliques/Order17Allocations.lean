import Order17Census

namespace DegreeFiveOClique.Census

/-- A census coordinate can use one unit of several resources. Multiple
occurrences of the same resource count separately. -/
structure Slot where
  limit : Nat
  charges : List (Fin 16)
  deriving Repr

abbrev Capacity := Fin 16 → ℤ

def weight (q : Slot) (k : Nat) (r : Fin 16) : ℤ := k * (q.charges.count r : Nat)

def subtract (cap : Capacity) (q : Slot) (k : Nat) : Capacity :=
  fun r => cap r - weight q k r

/-- A signed capacity makes subtraction exact throughout the search. -/
def fits (cap : Capacity) (q : Slot) (k : Nat) : Bool :=
  q.charges.all fun r => decide (weight q k r ≤ cap r)

/-- Upon reaching the single-bit columns, the remaining four semidegrees
give their multiplicities uniquely. Resource 15 counts exterior columns. -/
def fillSingles (cap : Capacity) : List (List Nat) :=
  if cap 0 + cap 1 + cap 2 + cap 3 = cap 15 then
    [[(cap 0).toNat, (cap 1).toNat, (cap 2).toNat, (cap 3).toNat]]
  else []

/-- Any resource used by a positive coordinate bounds its multiplicity.
The multi-hit slots put surplus first, so most have only the zero choice. -/
def available (cap : Capacity) (q : Slot) : Nat :=
  match q.charges with
  | [] => q.limit
  | r :: _ => min q.limit (cap r).toNat

def allocations (cap : Capacity) : List Slot → List (List Nat)
  | [] => fillSingles cap
  | q :: qs => (List.range (available cap q + 1)).flatMap fun k =>
      if fits cap q k then
        (allocations (if k = 0 then cap else subtract cap q k) qs).map (k :: ·)
      else []

/-- Summed charges for a concrete list of coordinate values. -/
def used : List (Slot × Nat) → Capacity
  | [] => fun _ => 0
  | (q,k) :: tail => fun r => weight q k r + used tail r

private theorem used_nonneg (points : List (Slot × Nat)) (r : Fin 16) :
    0 ≤ used points r := by
  induction points with
  | nil => rfl
  | cons p tail ih =>
    exact add_nonneg (by unfold weight; positivity) ih

/-- Completeness of capacity pruning. The four singleton multiplicities
are recovered after every internal arc and multi-hit mask has been read. -/
theorem mem_allocations (points : List (Slot × Nat)) (cap : Capacity)
    (limits : ∀ p ∈ points, p.2 ≤ p.1.limit)
    (room : ∀ r, used points r ≤ cap r) (single : Fin 4 → Nat)
    (deg : ∀ i : Fin 4, cap i.val - used points i.val = single i)
    (cols : cap 15 - used points 15 = single 0 + single 1 + single 2 + single 3) :
    points.map Prod.snd ++ [single 0, single 1, single 2, single 3] ∈
      allocations cap (points.map Prod.fst) := by
  induction points generalizing cap with
  | nil =>
    have h (i : Fin 4) := deg i
    simp only [used, sub_zero] at h cols
    have e : cap 0 + cap 1 + cap 2 + cap 3 = cap 15 := by
      simpa using (show cap (0 : Fin 4).val + cap (1 : Fin 4).val +
        cap (2 : Fin 4).val + cap (3 : Fin 4).val = cap 15 by rw [h,h,h,h,cols])
    have eq (i : Fin 4) : single i = (cap i.val).toNat := by rw [h]; simp
    simpa [allocations, fillSingles, e] using And.intro (eq 0) ⟨eq 1, eq 2, eq 3⟩
  | cons p tail ih =>
    obtain ⟨q,k⟩ := p
    let left := if k = 0 then cap else subtract cap q k
    have hl (r : Fin 16) : left r = cap r - weight q k r := by
      by_cases hk : k = 0 <;> simp [left,hk,subtract,weight]
    have hf : fits cap q k = true := by
      apply List.all_eq_true.mpr
      intro r _
      have hr := room r
      have hn := used_nonneg tail r
      simp only [used] at hr
      exact decide_eq_true (by omega)
    have hk : k ≤ available cap q := by
      have lim := limits (q,k) (.head _)
      unfold available
      split
      · exact lim
      · rename_i r rs he
        have hr : r ∈ q.charges := by simp [he]
        have hw := of_decide_eq_true (List.all_eq_true.mp hf r hr)
        have hc : 1 ≤ (q.charges.count r : ℤ) := by
          exact_mod_cast List.count_pos_iff.mpr hr
        have hm := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
        simp only [weight, Nat.cast_mul] at hw
        exact le_min lim (by omega)
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    rw [if_pos hf]
    apply List.mem_map.mpr
    refine ⟨_, ih left (fun p hp => limits p (.tail _ hp)) ?_ ?_ ?_, rfl⟩
    · intro r
      have hr := room r
      simp only [used] at hr
      rw [hl]
      omega
    · intro i
      rw [hl]
      have hi := deg i
      simp only [used] at hi
      omega
    · rw [hl]
      simp only [used] at cols
      omega

end DegreeFiveOClique.Census
