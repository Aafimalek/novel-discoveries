import Init

/-!
# Gilbert Komin's conjecture on the first number requiring n repdigits

The obstruction adapts Noah Puckett's digit-capacity argument.
The reverse bound uses greedy normalization and chains of repunit splits.
See README.md for the proof and references.
-/

namespace Repdigits

/-! ## Repunits and capacity -/

/-- Decimal repunit of length j. -/
def R : Nat → Nat
  | 0 => 0
  | j+1 => 10 * R j + 1

theorem repunit (j : Nat) : 9 * R j + 1 = 10^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [R, Nat.pow_succ]; omega

theorem grows (j : Nat) : j ≤ R j := by
  induction j with
  | zero => omega
  | succ j ih => rw [R]; omega

/-- A sum of at most k repdigits, with repetition allowed.
Zero coefficients pad shorter sums. -/
inductive Can : Nat → Nat → Prop
  | empty : Can 0 0
  | add {k x d j : Nat} : Can k x → d ≤ 9 → 0 < j → Can (k+1) (x + d * R j)

theorem Can.pad {k x : Nat} (h : Can k x) : Can (k+1) x := by
  simpa using h.add (by decide : 0 ≤ 9) (by decide : 0 < 1)

theorem Can.weaken {k l x : Nat} (h : Can k x) (hl : k ≤ l) : Can l x := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.pad

theorem Can.column {k x b d j : Nat} (h : Can k x) (hd : d ≤ 9*b) (hj : 0 < j) :
    Can (k+b) (x + d * R j) := by
  induction b generalizing d with
  | zero =>
    have : d = 0 := by omega
    simpa [this]
  | succ b ih =>
    have e := (ih (d := d-min d 9) (by omega)).add (d := min d 9) (by omega) hj
    rw [Nat.add_assoc x, ← Nat.add_mul, show d-min d 9+min d 9 = d by omega] at e
    exact e

/-- A convenient form of Komin's candidate at index l+1. -/
def target (l : Nat) := 3 * R l - (l + 1110)

theorem target_eq {l : Nat} (hl : 4 ≤ l) :
    target l + l + 1110 = 3 * R l := by
  have h : l + 1110 ≤ 3 * R l := by
    induction hl with
    | refl => decide
    | step _ ih => rw [R]; omega
  unfold target
  omega

/-! ## The target cannot be a shorter sum -/

/- Write 9N+C = 10X, where C is the sum of the repeated digits.
X stores the coefficients in base 10 before carrying. -/
private inductive Packed : Nat → Nat → Nat → Prop
  | zero : Packed 0 0 0
  | step {k x c d : Nat} (j : Nat) : Packed k x c → d ≤ 9 →
      Packed (k+1) (x + d * 10^j) (c+d)

private theorem pack {k n : Nat} (h : Can k n) :
    ∃ x c, Packed k x c ∧ 9*n+c = 10*x := by
  induction h with
  | empty => exact ⟨0, 0, .zero, rfl⟩
  | @add k n d j _ hd hj ih =>
    obtain ⟨x,c,hp,he⟩ := ih
    cases j with
    | zero => omega
    | succ j =>
      refine ⟨_, _, hp.step j hd, ?_⟩
      have e := congrArg (fun w => d*w) (repunit (j+1))
      simp only [Nat.pow_succ] at e
      grind

private theorem limits {k x c : Nat} (h : Packed k x c) : c ≤ 9*k ∧ c ≤ x := by
  induction h with
  | zero => decide
  | @step k x c d j _ hd ih =>
    have e := Nat.mul_le_mul_left d (show 1 ≤ 10^j from Nat.pow_pos (by decide))
    omega

private theorem splitColumn {k x c : Nat} (h : Packed k x c) :
    ∃ a b d y z, Packed b y z ∧ k = a+b ∧ x = d+10*y ∧ c = d+z ∧ d ≤ 9*a := by
  induction h with
  | zero => exact ⟨0,0,0,0,0,.zero,by decide⟩
  | @step k x c f j _ hf ih =>
    obtain ⟨a,b,d,y,z,hp,hk,hx,hc,hd⟩ := ih
    cases j with
    | zero => exact ⟨a+1,b,d+f,y,z,hp,by simp only [Nat.pow_zero, Nat.mul_one]; omega⟩
    | succ j =>
      refine ⟨a,b+1,d,_,_,hp.step j hf, ?_⟩
      rw [Nat.pow_succ]
      grind

/-- Decimal words beginning with 2 and followed by zeros and nines,
indexed by their value and digit sum. -/
private inductive Word : Nat → Nat → Prop
  | two : Word 2 2
  | next {u a m : Nat} : Word u a → (m = 0 ∨ m = 9) → Word (10*u+m) (a+m)

private theorem peel {k x c u m t : Nat} (h : Packed k x c)
    (he : x+t = 10*u+m) (hm : m ≤ 9) :
    ∃ b y z v, Packed b y z ∧ y+v = u ∧ c+t = z+m+10*v ∧
      9*b+c ≤ 9*k+z ∧ (m = 0 → 0 < t → 0 < v) := by
  obtain ⟨a,b,d,y,z,hp,hk,hx,hc,hd⟩ := splitColumn h
  exact ⟨b,y,z,u-y,hp,by omega⟩

private theorem digitBound {u a : Nat} (w : Word u a) {k x c t : Nat}
    (h : Packed k x c) (he : x+t = u) : a ≤ c+t := by
  induction w generalizing k x c t with
  | two =>
    obtain ⟨_,_,_,_,_,p,_,_,_,_⟩ := splitColumn h
    have := limits p
    omega
  | @next u a m _ hm ih =>
    obtain ⟨b,y,z,v,hp,hy,hc,_,_⟩ := peel h he (by omega)
    have := ih hp hy
    omega

private theorem wordSum {u a : Nat} (w : Word u a) : ∃ r, a = 9*r+2 := by
  induction w with
  | two => exact ⟨0,rfl⟩
  | next _ hm ih =>
    obtain ⟨r,hr⟩ := ih
    rcases hm with h|h
    · exact ⟨r, by omega⟩
    · exact ⟨r+1, by omega⟩

/-- With at most seven units of unused digit capacity, an incoming
positive carry cannot continue under this budget. -/
private theorem impossible {u a : Nat} (w : Word u a) {k x c t : Nat}
    (h : Packed k x c) (he : x+t = u) (hs : 9*k ≤ c+7)
    (hc : c+10*t = a+27) : False := by
  induction w generalizing k x c t with
  | two =>
    obtain ⟨_,_,_,_,_,p,_,_,_,_⟩ := splitColumn h
    have := limits p
    omega
  | @next u a m w hm ih =>
    obtain ⟨b,y,z,v,hp,hy,hc',hl,_⟩ := peel h he (by omega)
    have hb := digitBound w hp hy
    have hz := limits hp
    obtain ⟨r,hr⟩ := wordSum w
    have ht : t = 0 := by
      have hk := limits h
      have ht3 : t+v ≤ 3 := by omega
      by_cases hzero : t = 0
      · exact hzero
      have h2 : 2 ≤ t := by
        by_cases h1 : t = 1
        · rcases hm with hm|hm <;> omega
        · omega
      have hhi : b ≥ r+1 := by omega
      by_cases hv : v = 0
      · have hbig : b ≥ r+2 ∨ t = 3 := by
          by_cases e : t = 2 <;> omega
        rcases hm with hm|hm <;> omega
      rcases hm with hm|hm <;> omega
    exact ih hp hy (by omega) (by omega)

private theorem nines (d : Nat) : Word (3*10^d - 1) (9*d+2) := by
  induction d with
  | zero => exact .two
  | succ d ih =>
    have hp : 0 < 10^d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, show 3*(10^d*10)-1 = 10*(3*10^d-1)+9 by omega,
      show 9*(d+1)+2 = 9*d+2+9 by omega]
    exact .next ih (.inr rfl)

theorem obstruction {l : Nat} (hl : 4 ≤ l) : ¬ Can l (target l) := by
  obtain ⟨d,rfl⟩ : ∃ d, l = d+4 := ⟨l-4,by omega⟩
  intro h
  obtain ⟨x,c,hp,he⟩ := pack h
  have ht := target_eq hl
  have hr := repunit (d+4)
  rw [Nat.pow_add] at hr
  have hc := limits hp
  let u := 3*10^d - 1
  have hpos : 0 < 10^d := Nat.pow_pos (by decide)
  have ex : ∃ t, x+t = 10*(10*(10*u)) ∧ c+10*t = 9*d+2+27 := by
    exact ⟨10*(10*(10*u))-x, by unfold u; omega⟩
  obtain ⟨t,hx,htc⟩ := ex
  have w : Word u (9*d+2) := nines d
  by_cases ht0 : t = 0
  · have wz := ((w.next (m := 0) (.inl rfl)).next (m := 0) (.inl rfl)).next (m := 0) (.inl rfl)
    exact impossible wz hp hx (by omega) htc
  · obtain ⟨_,_,_,v,p₁,e₁,c₁,_,g₁⟩ := peel (m := 0) hp hx (by decide)
    obtain ⟨_,_,_,r,p₂,e₂,c₂,_,g₂⟩ := peel (m := 0) p₁ e₁ (by decide)
    obtain ⟨_,_,_,s,p₃,e₃,c₃,_,g₃⟩ := peel (m := 0) p₂ e₂ (by decide)
    have hv := g₁ rfl (by omega)
    have hr' := g₂ rfl hv
    have hs := g₃ rfl hr'
    have := digitBound w p₃ e₃
    omega

/-! ## Greedy normalization -/

/-- Positive coefficients from lengths s+1 through l. -/
inductive Row (s : Nat) : Nat → Nat → Prop
  | nil : Row s s 0
  | push {l w d : Nat} : Row s l w → 1 ≤ d → d ≤ 9 → Row s (l+1) (w + d*R (l+1))

theorem Row.size {s l w : Nat} (h : Row s l w) : s ≤ l := by
  induction h <;> omega

theorem Row.realize {s l w : Nat} (h : Row s l w) : Can (l-s) w := by
  induction h with
  | nil => rw [Nat.sub_self]; exact .empty
  | @push l w d p _ hd ih =>
    have := p.size
    rw [show l+1-s = l-s+1 by omega]
    exact ih.add hd (by omega)

theorem Row.peel {s l w : Nat} (h : Row s (l+1) w) (hl : s ≤ l) :
    ∃ x d, Row s l x ∧ 1 ≤ d ∧ d ≤ 9 ∧ w = x+d*R (l+1) := by
  cases h with
  | nil => omega
  | push p h₁ h₂ => exact ⟨_,_,p,h₁,h₂,rfl⟩

private theorem greedy {l n : Nat} (hl : 0 < l) (hn : n < R (l+1)) :
    ∃ r d, r < R l ∧ d ≤ 10 ∧ (d = 10 → r = 0) ∧ n = r+d*R l := by
  have hp := grows l
  have hpos : 0 < R l := by omega
  have e := Nat.mod_add_div n (R l)
  have he : n / R l ≤ 10 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [R] at hn
    omega
  rw [Nat.mul_comm (R l)] at e
  refine ⟨_,_,Nat.mod_lt n hpos,he,?_,e.symm⟩
  intro h
  rw [h] at e
  rw [R] at hn
  omega

theorem cheap {l n : Nat} (hn : n < R (l+1)) : Can (l+1) n := by
  induction l generalizing n with
  | zero =>
    have : n = 0 := by change n < 1 at hn; omega
    rw [this]; exact Can.empty.pad
  | succ l ih =>
    obtain ⟨r,d,hr,hd,ht,rfl⟩ := greedy (by omega) hn
    by_cases e : d = 10
    · rw [ht e]
      exact (Can.empty.column (b := 2) (by omega) (by omega)).weaken (by omega)
    · exact (ih hr).add (by omega) (by omega)

/-- A greedy expansion either fits or has a terminal string of nines
above a coefficient ten. Normalizing that string leaves a deficit s. -/
theorem normalize {l n : Nat} (hn : n < R (l+1)) :
    Can l n ∨ n+l = R (l+1) ∨ ∃ s, 0 < s ∧ s < l ∧ Row s l (n+s) := by
  induction l generalizing n with
  | zero =>
    have : n = 0 := by change n < 1 at hn; omega
    rw [this]; exact .inl .empty
  | succ l ih =>
    obtain ⟨r,d,hr,hd,ht,rfl⟩ := greedy (by omega) hn
    by_cases e : d = 10
    · rw [ht e,e]
      cases l with
      | zero => right; left; decide
      | succ j =>
        left
        exact (Can.empty.column (b := 2) (by decide) (by omega)).weaken (by omega)
    by_cases f : d = 0
    · left; rw [f, Nat.zero_mul, Nat.add_zero]; exact cheap hr
    rcases ih hr with h | h | ⟨s,hp,hs,h⟩
    · exact .inl (h.add (by omega) (by omega))
    · by_cases g : d = 9
      · right; left; rw [g, show R (l+1+1) = 10*R (l+1)+1 from rfl]; omega
      right; right
      have hl : 0 < l := by
        apply Nat.pos_of_ne_zero; intro he
        rw [show l=0 by omega] at h hr
        change r+0=1 at h
        change r<1 at hr
        omega
      refine ⟨l,hl,by omega,?_⟩
      rw [show r+d*R (l+1)+l = 0+(d+1)*R (l+1) by rw [Nat.succ_mul]; omega]
      exact Row.nil.push (by omega) (by omega)
    · right; right
      refine ⟨s,hp,by omega,?_⟩
      rw [show r+d*R (l+1)+s = r+s+d*R (l+1) by omega]
      exact h.push (by omega) (by omega)

/-! ## Paying a deficit by splitting repunits -/

/-- Drop a column, including one of the initial zero columns. -/
private theorem cut {s l w : Nat} (h : Row s (l+1) w) :
    ∃ t z d e, Row t l z ∧ w = z + d*R (l+1) ∧ d ≤ 9*e ∧
      l+1-s = l-t+e := by
  cases h with
  | nil => exact ⟨l,0,0,0,.nil,by simp⟩
  | @push _ _ d p _ hd =>
    have := p.size
    exact ⟨s,_,d,1,p,rfl,hd,by omega⟩

/-- A chain of borrows beginning with one or two units. A final step
of size three handles an odd total when the chain starts with two. -/
private def Plan (b k : Nat) : Prop :=
  (b = 1 ∧ 1 ≤ k) ∨ (b = 2 ∧ (k = 2 ∨ 4 ≤ k)) ∨ (b = 3 ∧ k = 3)

private theorem nextPlan {b k : Nat} (h : Plan b k) (hne : k ≠ b) :
    ∃ a, b ≤ a ∧ a ≤ 3 ∧ Plan a (k-b) := by
  unfold Plan at *
  by_cases hb : b = 1
  · exact ⟨1, by omega⟩
  by_cases hk : k = 5
  · exact ⟨3, by omega⟩
  exact ⟨2, by omega⟩

/-- Pay k units of deficit using a leading coefficient b.
At each step b copies of R(l+2) are replaced by 10b copies of R(l+1)
and b units. Reserve a copies for the next step. -/
private theorem chain {s l w b k : Nat} (h : Row s l w) (hp : Plan b k)
    (hk : k ≤ l) :
    ∃ n, Can (l-s+k+1) n ∧ n+k = w + b*R (l+1) := by
  induction l generalizing s w b k with
  | zero => unfold Plan at hp; omega
  | succ l ih =>
    obtain ⟨t,z,d,e,hw,rfl,hd,he⟩ := cut h
    have eq : z + d*R (l+1) + b*R (l+2) = z+(d+10*b)*R (l+1)+b := by
      rw [show R (l+2) = 10*R (l+1)+1 from rfl]
      grind
    have hb : 1 ≤ b ∧ b ≤ 3 ∧ b ≤ k := by unfold Plan at hp; omega
    rw [eq]
    by_cases hlast : k = b
    · refine ⟨z+(d+10*b)*R (l+1), ?_, ?_⟩
      · have g := hw.realize.column (d := d+10*b) (b := e+b+1)
          (j := l+1) (by omega) (by omega)
        -- Fix the represented value before changing the budget.
        exact g.weaken (by omega)
      · omega
    obtain ⟨a,ha,ha',hp'⟩ := nextPlan hp hlast
    obtain ⟨n,hn,en⟩ := ih hw hp' (by omega)
    have g := hn.column (d := d+10*b-a) (b := e+b) (j := l+1) (by omega) (by omega)
    refine ⟨_, g.weaken (by omega), ?_⟩
    have et : (d+10*b)*R (l+1) = (d+10*b-a)*R (l+1) + a*R (l+1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

theorem useTop {s l w b n : Nat} (h : Row s l w) (hp : b = 1 ∨
    (b = 2 ∧ (s = 2 ∨ 4 ≤ s))) (hs : 0 < s) (hn : n+s = w+b*R (l+1)) :
    Can (l+1) n := by
  have hl := h.size
  obtain ⟨v,hv,ev⟩ := chain (k := s) (b := b) h (by unfold Plan; omega) hl
  rw [show n = v by omega]
  exact hv.weaken (by omega)

/-! ## Using a coefficient below nine -/

/-- Strictly smaller than the row with every coefficient nine. -/
def Light (s l w : Nat) := w + R (s+1) + (l-s) < R (l+1)

theorem shorter {s l w : Nat} (h : Row s l w) (hw : Light s l w) : s < l := by
  cases h with
  | nil => unfold Light at hw; omega
  | push p _ _ => have := p.size; omega

theorem removeNine {s l w : Nat} (h : Row s l w)
    (hw : Light s (l+1) (w+9*R (l+1))) : Light s l w := by
  have := h.size
  unfold Light at *
  rw [show R (l+1+1) = 10*R (l+1)+1 from rfl] at hw
  omega

/-- Borrow once at the first coefficient below nine, reading downwards. -/
theorem one {l w a : Nat} (h : Row 1 l w) (hw : Light 1 l w)
    (ha : 1 ≤ a) (ha' : a ≤ 9) :
    ∃ n, Can (l+1) n ∧ n+1 = w+a*R (l+1) := by
  induction h generalizing a with
  | nil => unfold Light at hw; omega
  | @push l w d p hd hd' ih =>
    by_cases e : d = 9
    · subst d
      obtain ⟨n,hn,en⟩ := ih (removeNine p hw) hd hd'
      exact ⟨_,hn.add (j := l+2) ha' (by omega),by rw [Nat.add_right_comm n, en]⟩
    have hl := p.size
    have g := p.realize.column (b := 2) (d := d+10) (j := l+1) (by omega) (by omega)
    have f := g.add (d := a-1) (j := l+2) (by omega) (by omega)
    refine ⟨_,f.weaken (by omega),?_⟩
    have r : R (l+2) = 10*R (l+1)+1 := rfl
    have ea : a-1+1 = a := by omega
    grind

/-- Three successive borrows change four adjacent coefficients by
+10, +9, +9, -1. The leading three coefficients are supplied separately. -/
theorem three {l w a b c : Nat} (h : Row 3 l w) (hw : Light 3 l w)
    (ha : 1 ≤ a) (ha' : a ≤ 9) (hb : 1 ≤ b) (hb' : b ≤ 9) (hc : 1 ≤ c) (hc' : c ≤ 9) :
    ∃ n, Can (l+3) n ∧ n+3 = w+a*R (l+1)+b*R (l+2)+c*R (l+3) := by
  induction h generalizing a b c with
  | nil => unfold Light at hw; omega
  | @push l w d p hd hd' ih =>
    by_cases e : d = 9
    · subst d
      obtain ⟨n,hn,en⟩ := ih (removeNine p hw) hd hd' ha ha' hb hb'
      exact ⟨_,hn.add (j := l+4) hc' (by omega),by rw [Nat.add_right_comm n, en]⟩
    have hl := p.size
    have g := p.realize.column (b := 2) (d := d+10) (j := l+1) (by omega) (by omega)
    have f := g.column (b := 2) (d := a+9) (j := l+2) (by omega) (by omega)
    have u := f.column (b := 2) (d := b+9) (j := l+3) (by omega) (by omega)
    have v := u.add (d := c-1) (j := l+4) (by omega) (by omega)
    refine ⟨_,v.weaken (by omega),?_⟩
    have r : R (l+2) = 10*R (l+1)+1 := rfl
    have r' : R (l+3) = 10*R (l+2)+1 := rfl
    have r'' : R (l+4) = 10*R (l+3)+1 := rfl
    have ec : c-1+1 = c := by omega
    grind

/-! ## Every smaller integer is covered -/

/-- When the leading coefficient is two, consuming it completely can
pay the deficit three with increments 10 and 19 in the next two columns. -/
private theorem finishPair {l w a b k i j : Nat} (h : Can k w)
    (ha : a+10 ≤ 9*i) (hb : b+19 ≤ 9*j) (hk : k+i+j ≤ l+3) :
    ∃ n, Can (l+3) n ∧ n+3 = w+a*R (l+1)+b*R (l+2)+2*R (l+3) := by
  have g := h.column (j := l+1) ha (by omega)
  have f := g.column (j := l+2) hb (by omega)
  refine ⟨_, f.weaken hk, ?_⟩
  have r : R (l+2) = 10*R (l+1)+1 := rfl
  have r' : R (l+3) = 10*R (l+2)+1 := rfl
  grind

private theorem threeTop {l w : Nat} (h : Row 3 l w) (hw : Light 3 l w) :
    ∃ n, Can (l+1) n ∧ n+3 = w+2*R (l+1) := by
  have hl := shorter h hw
  match l with
  | 0 | 1 | 2 | 3 => omega
  | 4 =>
    obtain ⟨z,b,p,hb,hb',rfl⟩ := h.peel (by decide)
    have e : z = 0 := by
      cases p with
      | nil => rfl
      | push g _ _ => have := g.size; omega
    subst z
    have hb8 : b ≤ 8 := by
      by_cases he : b = 9
      · subst b; have := shorter p (removeNine p hw); omega
      · omega
    exact finishPair (l := 2) (a := 0) (b := b) (i := 2) (j := 3)
      Can.empty (by decide) (by omega) (by decide)
  | l+5 =>
    obtain ⟨y,b,p,hb,hb',rfl⟩ := h.peel (by omega)
    obtain ⟨z,a,q,ha,ha',rfl⟩ := p.peel (by omega)
    by_cases eb : b = 9
    · subst b
      by_cases ea : a = 9
      · subst a
        exact three q (removeNine q (removeNine p hw)) ha ha' hb hb' (by decide) (by decide)
      exact finishPair (l := l+3) (i := 2) (j := 4) q.realize (by omega) (by omega) (by omega)
    exact finishPair (l := l+3) (i := 3) (j := 3) q.realize (by omega) (by omega) (by omega)


theorem coverage {l n : Nat} (hl : 4 ≤ l) (hn : n < target l) : Can l n := by
  have ht := target_eq hl
  have hr : n < R (l+1) := by rw [R]; omega
  rcases normalize hr with h | h | ⟨s,hs,hs',h⟩
  · exact h
  · rw [R] at h; omega
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨w,b,p,hb,hb',e⟩ := h.peel (by omega)
    have hb2 : b ≤ 2 := by
      by_cases g : 3 ≤ b
      · have := Nat.mul_le_mul_right (R (l+1)) g
        omega
      · omega
    by_cases good : b = 1 ∨ (b = 2 ∧ (s = 2 ∨ 4 ≤ s))
    · exact useTop p good hs e
    have be : b = 2 := by omega
    subst b
    rcases (show s = 1 ∨ s = 3 by omega) with h1|h3
    · subst s
      have hw : Light 1 l w := by
        unfold Light
        rw [show R (1+1) = 11 from rfl]
        omega
      obtain ⟨v,hv,ev⟩ := one p hw (a := 2) (by decide) (by decide)
      rw [show n = v by omega]
      exact hv
    · subst s
      have hw : Light 3 l w := by
        unfold Light
        rw [show R (3+1) = 1111 from rfl]
        omega
      obtain ⟨v,hv,ev⟩ := threeTop p hw
      rw [show n = v by omega]
      exact hv

/-! ## The conjecture in terms of lists of positive repdigits -/

def Repdigit (x : Nat) : Prop :=
  ∃ j d : Nat, 0 < j ∧ 1 ≤ d ∧ d ≤ 9 ∧ x = d * ((10^j-1)/9)

def Represents (xs : List Nat) (m : Nat) : Prop :=
  xs.sum = m ∧ ∀ x ∈ xs, Repdigit x

/-- The least integer whose shortest representation has length n. -/
def IsFirst (n m : Nat) : Prop :=
  (∃ xs, Represents xs m ∧ xs.length = n) ∧
  (∀ xs, Represents xs m → n ≤ xs.length) ∧
  (∀ u < m, ∃ xs, Represents xs u ∧ xs.length < n)

private theorem closed (j : Nat) : (10^j-1)/9 = R j := by
  have := repunit j
  omega

private theorem lists {k m : Nat} (h : Can k m) :
    ∃ xs, Represents xs m ∧ xs.length ≤ k := by
  induction h with
  | empty => exact ⟨[],by simp [Represents]⟩
  | @add k m d j _ hd hj ih =>
    obtain ⟨xs,⟨he,hr⟩,hl⟩ := ih
    by_cases h0 : d = 0
    · rw [h0,Nat.zero_mul,Nat.add_zero]
      exact ⟨xs,⟨he,hr⟩,by omega⟩
    refine ⟨d*R j :: xs, ⟨by simp [he, Nat.add_comm], ?_⟩, by simp [hl]⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact ⟨j,d,hj,by omega,hd,by rw [closed, e]⟩
    · exact hr x e

private theorem fromList (xs : List Nat) (hr : ∀ x ∈ xs, Repdigit x) :
    Can xs.length xs.sum := by
  induction xs with
  | nil => exact .empty
  | cons a xs ih =>
    obtain ⟨j,d,hj,_,hd,e⟩ := hr a (by simp)
    have f := ih (fun x hx => hr x (by simp [hx]))
    rw [List.sum_cons, e, closed, Nat.add_comm, List.length_cons]
    exact f.add hd hj

theorem first {l : Nat} (hl : 4 ≤ l) : IsFirst (l+1) (target l) := by
  have lower : ∀ xs, Represents xs (target l) → l+1 ≤ xs.length := by
    intro xs hr
    have h := fromList xs hr.2
    rw [hr.1] at h
    by_cases hlen : xs.length ≤ l
    · exact (obstruction hl (h.weaken hlen)).elim
    · omega
  have hp : 0 < target l := by
    have h := lower []
    by_cases he : target l = 0
    · have := h (by simp [Represents, he])
      simp at this
    · omega
  have small := coverage hl (show target l - 1 < target l by omega)
  have hit : Can (l+1) (target l) := by
    have h := small.add (by decide : 1 ≤ 9) (by decide : 0 < 1)
    rw [show target l-1 + 1*R 1 = target l by change target l-1+1=target l; omega] at h
    exact h
  obtain ⟨xs,hx,hlen⟩ := lists hit
  refine ⟨⟨xs,hx,Nat.le_antisymm hlen (lower xs hx)⟩, lower, ?_⟩
  intro u hu
  obtain ⟨ys,hy,hly⟩ := lists (coverage hl hu)
  exact ⟨ys,hy,by omega⟩

/-- Gilbert Komin's conjecture for OEIS A336748, including attainment. -/
theorem komin (n : Nat) (hn : 5 ≤ n) :
    IsFirst n ((10^(n-1) - 3*n - 3328)/3) := by
  have h : 4 ≤ n-1 := by omega
  have ht := target_eq h
  have hr := repunit (n-1)
  have e : (10^(n-1) - 3*n - 3328)/3 = target (n-1) := by omega
  rw [e]
  exact (show n-1+1=n by omega) ▸ first h

end Repdigits

#print axioms Repdigits.obstruction
#print axioms Repdigits.coverage
#print axioms Repdigits.komin
