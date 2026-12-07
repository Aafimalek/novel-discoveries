import Deletion

namespace Golomb

/-- Convert a finite list of excluded positions to its actual mark word. -/
def certificateWord (M : Nat) (excluded : List Nat) : List Bool :=
  (List.range (M+1)).map (fun i => !(excluded.contains i))

/-- Once both explicit feasible words are checked, the universal lower bounds
give the exact threshold and the exact one-below diameter. -/
theorem optimaOfTwoWords (b g M q t : Nat) (w₀ w₁ : List Bool)
    (positive : 1 < g) (width : M+2=g+2*b)
    (cut : b=slots q+t) (formula : weight q+q*t=g+b)
    (first : Realizes g (g+b) M w₀)
    (second : Realizes (g-1) (g-1+b) M w₁) :
    IsThreshold b g ∧ IsMinDiameter (g-1) (g-1+b) M := by
  constructor
  · refine ⟨⟨by omega,M,_,width,first⟩,?_⟩
    rintro c ⟨_,m,w,e,l,_,_,cnt,ad⟩
    have h := thresholdLower w c b q t ad cnt (by omega) cut
    omega
  · refine ⟨⟨_,second⟩,?_⟩
    rintro m w ⟨l,_,_,cnt,ad⟩
    have h := oneBelowLower w (g-1) b q t ad cnt (by omega) cut
    omega

/-- Specialized form when the second word just removes one mark. -/
theorem optimaOfCertificate (b g M q t x : Nat) (excluded : List Nat)
    (positive : 1 < g) (width : M+2=g+2*b)
    (cut : b=slots q+t) (formula : weight q+q*t=g+b)
    (first : Realizes g (g+b) M (certificateWord M excluded))
    (second : Realizes (g-1) (g-1+b) M (certificateWord M (x::excluded))) :
    IsThreshold b g ∧ IsMinDiameter (g-1) (g-1+b) M :=
  optimaOfTwoWords b g M q t _ _ positive width cut formula first second

theorem realizesCertificateWord (g n M : Nat) (excluded : List Nat)
    (ends : (certificateWord M excluded)[0]? = some true ∧
      (certificateWord M excluded)[M]? = some true)
    (marks : (certificateWord M excluded).count true = n)
    (distances : fits g (certificateWord M excluded) = true) :
    Realizes g n M (certificateWord M excluded) :=
  ⟨by simp [certificateWord], ends.1, ends.2, marks, (fits_iff ..).mp distances⟩

#print axioms optimaOfCertificate
#print axioms realizesCertificateWord

end Golomb
