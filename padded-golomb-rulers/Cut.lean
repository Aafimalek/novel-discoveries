import Std

namespace Golomb.Cut

/-- Left endpoints at distance d in a list of distinct coordinates. -/
def count (xs : List Nat) (d : Nat) := xs.countP (fun x => xs.contains (x+d))

theorem translateCount (xs : List Nat) (c d : Nat) :
    count (xs.map (·+c)) d = count xs d := by
  simp only [count, List.countP_map]
  apply List.countP_congr
  intro x _
  simp [List.mem_map]
  constructor
  · rintro ⟨a,ha,eq⟩
    have e : a=x+d := by omega
    exact e ▸ ha
  · intro he; exact ⟨x+d,he,by omega⟩

theorem internal (xs ys : List Nat) (d : Nat) :
    count xs d + count ys d ≤ count (xs++ys) d := by
  unfold count
  rw [List.countP_append]
  apply Nat.add_le_add <;> apply List.countP_mono_left <;>
    intro x hx h <;> simp_all

private theorem unionBound (xs : List Nat) (p q : Nat → Bool) :
    xs.countP (fun a => p a || q a) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> cases k : q a <;> simp [h,k] <;> omega

/-- Cutting a prefix into two blocks can create pairs only from starts in the
last d positions of the preceding block. The coordinates in each block are local. -/
theorem seam (u v : List Nat) (U V d : Nat)
    (hv : ∀ a∈v, a<V) :
    count (v ++ u.map (·+V)) d ≤ count (u ++ v.map (·+U)) d +
      v.countP (fun x => decide (V≤x+d)) := by
  let shifted := u.map (·+V)
  have noBack (x : Nat) (hx : x∈shifted) : x+d ∉ v := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    intro he
    have := hv _ he
    omega
  have second : shifted.countP (fun x => (v++shifted).contains (x+d)) = count shifted d := by
    apply List.countP_congr; intro x hx
    simp [noBack x hx]
  have first : v.countP (fun x => (v++shifted).contains (x+d)) ≤
          count v d + v.countP (fun x => decide (V≤x+d)) := by
    apply Nat.le_trans _ (unionBound v (fun x => v.contains (x+d)) (fun x => decide (V≤x+d)))
    apply List.countP_mono_left
    intro x _ hit
    simp only [List.contains_iff_mem,List.mem_append] at hit
    rcases hit with localHit|cross
    · simp [localHit]
    · obtain ⟨a,_,e⟩ := List.mem_map.mp cross
      have : V≤x+d := by omega
      simp [this]
  have old := internal u (v.map (·+U)) d
  rw [translateCount] at old
  change (v++shifted).countP _ ≤ _
  rw [List.countP_append, second]
  have tr : count shifted d = count u d := translateCount ..
  dsimp [shifted] at first tr ⊢
  omega

#print axioms seam
private theorem matchSpacing (f s A B i j i' j' : Nat) (hs : 0<s)
    (first : A+i*f=B+j*s) (second : A+i'*f=B+j'*s) (ordered : j<j') :
    f ≤ (j'-j)*Nat.gcd f s := by
  have eq : (j'-j)*s = i'*f-i*f := by rw [Nat.sub_mul]; omega
  have dividesF : f ∣ (j'-j)*s := by
    rw [eq]; exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  have divides := Nat.lcm_dvd dividesF (Nat.dvd_mul_left s (j'-j))
  have step := Nat.le_of_dvd (Nat.mul_pos (by omega) hs) divides
  have scaled := Nat.mul_le_mul_right (Nat.gcd f s) step
  rw [Nat.lcm_mul_gcd] at scaled
  have le : f*s≤((j'-j)*Nat.gcd f s)*s := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scaled
  exact Nat.le_of_mul_le_mul_right le hs

/-- Three matches of two progression phases require two separated index jumps.
A and B include the translation by the target distance. -/
theorem noThreeMatches (f s A B span : Nat) (hs : 0<s)
    (small : span*Nat.gcd f s < 2*f)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Nat)
    (m₁ : A+i₁*f=B+j₁*s) (m₂ : A+i₂*f=B+j₂*s) (m₃ : A+i₃*f=B+j₃*s)
    (h₁ : j₁<j₂) (h₂ : j₂<j₃) (endIndex : j₃≤span) : False := by
  have x := matchSpacing f s A B i₁ j₁ i₂ j₂ hs m₁ m₂ h₁
  have y := matchSpacing f s A B i₂ j₂ i₃ j₃ hs m₂ m₃ h₂
  have z := Nat.mul_le_mul_right (Nat.gcd f s) (show j₂-j₁+(j₃-j₂)≤span by omega)
  rw [Nat.add_mul] at z
  omega

/-- For d<2N and N<2H², even the longer distance regime fits only two
matches per phase pair. sep is the number of complete intervening rows. -/
theorem extendedRowBudget (H b sep d q f : Nat) (hb : b<H)
    (gcdBound : q≤2*sep+3) (step : 4*H≤f)
    (geometry : (4*H)*(b*sep)≤d) (rangeBound : d<(4*H)*H) :
    (b-1)*q<2*f := by
  have inner := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt geometry rangeBound)
  have upper := Nat.mul_le_mul (show b-1≤b by omega) gcdBound
  rw [Nat.mul_add] at upper
  have rearr : b*(2*sep)=2*(b*sep) := by ac_rfl
  rw [rearr,Nat.mul_comm b 3] at upper
  omega

#print axioms noThreeMatches
#print axioms extendedRowBudget
end Golomb.Cut
