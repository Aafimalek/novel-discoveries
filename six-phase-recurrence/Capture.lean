import FirstMeeting

namespace SixPhase

def jump (n x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => jump (n+1) (step (n+1) x) k

theorem advance (s i d : Nat) : orbit s (i+d) = jump (i+1) (orbit s i) d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i+(d+1) = (i+1)+d by omega, ih]
    rfl

private theorem three (n x : Nat) : 2*jump n x 3 ≤ x+6*(n+3) := by
  simp only [jump,step]
  (repeat' split) <;> omega

theorem dissipate (s j : Nat) : orbit s (3*j) ≤ s/2^j + 6*(3*j+1) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [Nat.mul_succ, advance, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := three (3*j+1) (orbit s (3*j))
    omega

/-- Every restart in this explicit interval has reached the original orbit by
the common deadline (3j+1)+d. -/
def reset (j d : Nat) : Prop := ∀ y, y ≤ 6*(3*j+1)+1 →
  jump (3*j+1) y d = a (3*j+d+1)

private theorem canonical_jump (i d : Nat) : jump (i+1) (a (i+1)) d = a (i+d+1) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change jump ((i+1)+1) (a ((i+1)+1)) d = _
    simpa only [Nat.add_assoc,Nat.add_comm 1 d] using ih (i+1)

theorem split_jump (n x u v : Nat) :
    jump n x (u+v) = jump (n+u) (jump n x u) v := by
  induction u generalizing n x with
  | zero => simp [jump]
  | succ u ih =>
    rw [Nat.succ_add]
    simpa only [jump,Nat.add_assoc,Nat.add_comm 1 u] using ih (n+1) (step (n+1) x)

private theorem stay {i y d : Nat} (h : jump (i+1) y d = a (i+d+1)) (v : Nat) :
    jump (i+1) y (d+v) = a (i+(d+v)+1) := by
  rw [split_jump,h,show i+1+d=i+d+1 by omega,canonical_jump]
  congr 1 <;> omega

theorem merge_by_reset {j d s : Nat} (cert : reset j d) (hs : s ≤ 2^j) :
    orbit s (3*j+d) = a (3*j+d+1) := by
  have bound := dissipate s j
  have q : s/2^j ≤ (2^j)/(2^j) := Nat.div_le_div_right hs
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  rw [Nat.div_self pos] at q
  rw [advance]
  exact cert _ (by omega)

theorem all_merge_iff_resets :
    (∀ s, 1 < s → ∃ i, orbit s i = a (i+1)) ↔
      ∀ T, ∃ j d, T ≤ j ∧ reset j d := by
  constructor
  · intro allSeeds T
    let j := T+1
    have one (y : Nat) : ∃ d, jump (3*j+1) y d = a (3*j+d+1) := by
      obtain ⟨s,hs,reach⟩ := liftValue (3*j-1) y
      rw [show 3*j-1+1=3*j by dsimp [j]; omega] at reach
      obtain ⟨i,hit⟩ := allSeeds s hs
      have later := together hit (3*j)
      rw [Nat.add_comm i (3*j)] at later
      rw [advance,reach] at later
      exact ⟨i,later⟩
    have finite (w : Nat) : ∃ d, ∀ y, y≤w → jump (3*j+1) y d = a (3*j+d+1) := by
      induction w with
      | zero =>
        obtain ⟨d,hd⟩ := one 0
        exact ⟨d, fun y hy => by simpa [show y=0 by omega] using hd⟩
      | succ w ih =>
        obtain ⟨d,hd⟩ := ih
        obtain ⟨e,he⟩ := one (w+1)
        refine ⟨d+e,fun y hy => ?_⟩
        by_cases old : y ≤ w
        · exact stay (hd y old) e
        · rw [show y=w+1 by omega,Nat.add_comm d e]
          exact stay he d
    obtain ⟨d,hd⟩ := finite (6*(3*j+1)+1)
    exact ⟨j,d,by dsimp [j]; omega,hd⟩
  · intro arbitrarily s _
    obtain ⟨j,d,hj,cert⟩ := arbitrarily s
    have grows (k : Nat) : k ≤ 2^k := by
      induction k with
      | zero => decide
      | succ k ih => have := Nat.pow_pos (n := k) (by decide : 0 < 2); rw [Nat.pow_succ]; omega
    exact ⟨3*j+d,merge_by_reset cert (Nat.le_trans hj (grows j))⟩

/-- Binary search by value; each leaf represents a consecutive interval. -/
inductive Box where
  | interval (lo width : Nat)
  | fork (pivot : Nat) (left right : Box)

def Box.has : Box → Nat → Bool
  | .interval lo w, x => decide (lo ≤ x ∧ x < lo+w)
  | .fork p l r, x => if x < p then l.has x else r.has x

def Box.covers (lo hi : Nat) : Box → Bool
  | .interval a w => decide (a ≤ lo ∧ hi ≤ a+w)
  | .fork p l r => l.covers lo p && r.covers p hi

theorem Box.covered {b : Box} {lo hi x : Nat} (h : b.covers lo hi = true)
    (lower : lo ≤ x) (upper : x < hi) : b.has x = true := by
  induction b generalizing lo hi with
  | interval a w =>
    have bnd := of_decide_eq_true h
    change a ≤ lo ∧ hi ≤ a+w at bnd
    exact decide_eq_true (by omega : a ≤ x ∧ x < a+w)
  | fork p l r il ir =>
    simp only [Box.covers,Bool.and_eq_true] at h
    simp only [Box.has]
    split
    · exact il h.1 lower (by omega)
    · exact ir h.2 (by omega) upper

private def checkInterval (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | w+1 => f (lo+w) && checkInterval f lo w

private theorem interval_sound {f : Nat → Bool} {lo w x : Nat}
    (h : checkInterval f lo w = true) (hx : lo ≤ x ∧ x < lo+w) : f x = true := by
  induction w with
  | zero => omega
  | succ w ih =>
    simp only [checkInterval,Bool.and_eq_true] at h
    by_cases eq : x=lo+w
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

def Box.check (f : Nat → Bool) : Box → Bool
  | .interval lo w => checkInterval f lo w
  | .fork _ l r => l.check f && r.check f

theorem Box.check_fork (p : Nat) (l r : Box) (f : Nat → Bool) :
    (Box.fork p l r).check f = (l.check f && r.check f) := rfl

theorem Box.sound {b : Box} {f : Nat → Bool} {x : Nat} (h : b.check f = true)
    (hx : b.has x = true) : f x = true := by
  induction b with
  | interval lo w => exact interval_sound h (of_decide_eq_true hx)
  | fork p l r il ir =>
    simp only [Box.check,Bool.and_eq_true] at h
    simp only [Box.has] at hx
    split at hx
    · exact il h.1 hx
    · exact ir h.2 hx

theorem move {s n d : Nat} {b c : Box} (h : b.check (fun x => c.has (jump (n+1) x d)) = true)
    (hx : b.has (orbit s n) = true) : c.has (orbit s (n+d)) = true := by
  rw [advance]
  exact Box.sound (f := fun x => c.has (jump (n+1) x d)) h hx

end SixPhase

#print axioms SixPhase.all_merge_iff_resets
