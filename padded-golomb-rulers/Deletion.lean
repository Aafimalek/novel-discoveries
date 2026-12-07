import Foundations

namespace Golomb

private def starts (w : List Bool) (d : Nat) :=
  (List.range w.length).filter fun i => w[i]? == some true && w[d+i]? == some true

private theorem enumerateAligned (a b : List Bool) :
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

private theorem pairs_starts (w : List Bool) (d : Nat) :
    pairs true d w = (starts w d).length := by
  simp [pairs,enumerateAligned,starts,List.getElem?_drop,List.countP_eq_length_filter]

private theorem starts_set (w : List Bool) (d x : Nat) (hx : x<w.length) :
    starts (w.set x false) d =
      (starts w d).filter (fun i => x != i && x != d+i) := by
  unfold starts
  rw [List.filter_filter, List.length_set]
  apply List.filter_congr
  intro i _
  by_cases a : x=i <;> by_cases b : x=d+i <;>
    simp_all [bne_eq, Bool.and_comm, beq_eq_false_iff_ne.mpr]

def holes (w : List Bool) :=
  (List.range w.length).filter (fun i => w[i]? == some false)

def near (ys : List Nat) (D a : Nat) :=
  ys.filter (fun b => decide (a<b ∧ b≤a+2*D))

private def midpoints (ys : List Nat) (D : Nat) (as : List Nat) :=
  as.flatMap (fun a => (near ys D a).map (fun b => (a+b)/2))

private theorem midpointCount (ys as : List Nat) (D : Nat)
    (sparse : ∀ a ∈ as, (near ys D a).length ≤ 5) :
    (midpoints ys D as).length ≤ 5*as.length := by
  induction as with
  | nil => simp [midpoints]
  | cons a as ih =>
    have first := sparse a (by simp)
    have rest := ih (fun b hb => sparse b (by simp [hb]))
    simp [midpoints, Nat.mul_succ] at *; omega

private theorem memHoles (w : List Bool) (i : Nat) :
    i ∈ holes w ↔ i<w.length ∧ w[i]? = some false := by simp [holes]

private theorem interior (w : List Bool) (D : Nat)
    (room : 6*(holes w).length+2*(D+1)<w.length)
    (sparse : ∀ a ∈ holes w, (near (holes w) D a).length ≤ 5) :
    ∃ x, D<x ∧ x+D+1<w.length ∧ x ∉ holes w ∧ x ∉ midpoints (holes w) D (holes w) := by
  let bad := holes w ++ midpoints (holes w) D (holes w)
  let inside := List.range' (D+1) (w.length-2*(D+1))
  have hm := midpointCount (holes w) (holes w) D sparse
  have longer : bad.length < inside.length := by simp [bad, inside]; omega
  have existsX : ∃ x ∈ inside, x ∉ bad := by
    apply Classical.byContradiction
    intro no
    have sub : inside ⊆ bad := fun x hx => Classical.byContradiction (fun hn => no ⟨x,hx,hn⟩)
    have impossible : inside.length ≤ bad.length := List.Nodup.length_le_of_subset (List.nodup_range' 1) sub
    omega
  obtain ⟨x, hx, ok⟩ := existsX
  simp [inside, List.mem_range'_1] at hx
  simp [bad] at ok
  exact ⟨x,by omega,by omega,ok.1,ok.2⟩

/-- An actual marked position can be removed in any sufficiently roomy word with
at most five nearby holes per hole and strict slack for the long distances.
The returned word has the same length and one fewer mark. -/
theorem deleteMark (w : List Bool) (D g : Nat) (cap : Admissible (g+1) w)
    (slack : ∀ d, D<d → pairs true d w ≤ g)
    (room : 6*(holes w).length+2*(D+1)<w.length)
    (sparse : ∀ a ∈ holes w, (near (holes w) D a).length ≤ 5) :
    ∃ x, D<x ∧ x+D+1<w.length ∧ (w.set x false).length=w.length ∧
      (w.set x false).count true+1=w.count true ∧ Admissible g (w.set x false) := by
  obtain ⟨x,hleft,hright,notHole,notMid⟩ := interior w D room sparse
  have hx : x<w.length := by omega
  have marked : w[x] = true := by
    cases e : w[x] <;> simp_all [memHoles]
  have count := List.count_set (b:=true) (a:=false) hx
  have pos : 0 < w.count true := List.count_pos_iff.mpr (marked ▸ List.getElem_mem hx)
  refine ⟨x,hleft,hright,by simp,by simp [marked] at count; omega,?_⟩
  intro d hd
  rw [pairs_starts, starts_set w d x hx]
  have le := List.length_filter_le (fun i => x != i && x != d+i) (starts w d)
  by_cases short : d≤D
  · have yl : x-d < w.length := by omega
    have yr : x+d < w.length := by omega
    have neighbor : w[x-d] = true ∨ w[x+d] = true := by
      cases a : w[x-d] <;> cases b : w[x+d] <;> simp_all
      exfalso
      apply notMid
      have ay : x-d ∈ holes w := (memHoles _ _).mpr ⟨yl,by simp [a,List.getElem?_eq_getElem yl]⟩
      have by' : x+d ∈ holes w := (memHoles _ _).mpr ⟨yr,by simp [b,List.getElem?_eq_getElem yr]⟩
      apply List.mem_flatMap.mpr
      refine ⟨x-d,ay,List.mem_map.mpr ⟨x+d,?_,by omega⟩⟩
      simp [near,by']; omega
    have lost : ∃ i ∈ starts w d, ¬(x != i && x != d+i) := by
      rcases neighbor with hn|hn
      · refine ⟨x-d,?_,by simp [show d+(x-d)=x by omega]⟩
        simp [starts,yl,hn,show d+(x-d)=x by omega,
          List.getElem?_eq_getElem hx,marked]
      · refine ⟨x,?_,by simp⟩
        simp [starts,hx,marked,Nat.add_comm d x,
          List.getElem?_eq_getElem yr,hn]
    have strict := List.length_filter_lt_length_iff_exists.mpr lost
    have upper := cap d hd
    rw [pairs_starts] at upper
    omega
  · have upper := slack d (by omega)
    rw [pairs_starts] at upper
    omega

#print axioms deleteMark
/-- Feasible at diameter M, with both endpoints present. -/
def Realizes (g n M : Nat) (w : List Bool) : Prop :=
  w.length=M+1 ∧ w[0]?=some true ∧ w[M]?=some true ∧
    w.count true=n ∧ Admissible g w

def AtUnitDiameter (b g : Nat) : Prop :=
  0<g ∧ ∃ M w, M+2=g+2*b ∧ Realizes g (g+b) M w

def IsThreshold (b g : Nat) : Prop :=
  AtUnitDiameter b g ∧ ∀ cap, AtUnitDiameter b cap → g≤cap

def IsMinDiameter (g n M : Nat) : Prop :=
  (∃ w, Realizes g n M w) ∧ ∀ m w, Realizes g n m w → M≤m

/-- Reduction of both original optimization problems to explicit geometric
obligations on ONE specified word. The burden bounds, length, number of marks,
endpoint conditions, room and sparsity are hypotheses, not imported axioms. -/
theorem optimaOfConstruction (w : List Bool) (g b q t D M : Nat)
    (cut : b=slots q+t) (formula : weight q+q*t=(g+1)+b)
    (width : M+2=(g+1)+2*b) (len : w.length=M+1)
    (ends : w[0]?=some true ∧ w[M]?=some true) (marks : w.count true=(g+1)+b)
    (room : 6*(holes w).length+2*(D+1)<w.length)
    (sparse : ∀ a ∈ holes w, (near (holes w) D a).length≤5)
    (short : ∀ d, 0<d → d≤D → d≤2*b → burden w d<d)
    (medium : ∀ d, D<d → d≤2*b → burden w d+1<d) :
    IsThreshold b (g+1) ∧ IsMinDiameter g (g+b) M := by
  obtain ⟨cap,slack⟩ := slackOfBurden w g b D marks (by omega) short medium
  obtain ⟨x,xlo,xhi,newLen,newCount,newCap⟩ := deleteMark w D g cap slack room sparse
  constructor
  · refine ⟨⟨by omega,M,w,width,len,ends.1,ends.2,marks,cap⟩,?_⟩
    rintro c ⟨_,m,v,eqv,lv,_,_,nv,cv⟩
    have := thresholdLower v c b q t cv nv (by omega) cut
    omega
  · constructor
    · refine ⟨w.set x false,by omega,?_,?_,by omega,newCap⟩
      · simpa [List.getElem?_set_ne (show x≠0 by omega)] using ends.1
      · simpa [List.getElem?_set_ne (show x≠M by omega)] using ends.2
    · rintro m v ⟨lv,_,_,nv,cv⟩
      have := oneBelowLower v g b q t cv nv (by omega) cut
      omega

#print axioms optimaOfConstruction
/-- A distance lower bound on every pair of consecutive gaps adds along a run. -/
theorem manyGaps (ys : List Nat) (T : Nat)
    (two : ∀ i (hi : i+2<ys.length), ys[i]+T≤ys[i+2])
    (i n : Nat) (last : i+2*n<ys.length) :
    ys[i]+n*T≤ys[i+2*n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (by omega)
    have next := two (i+2*n) (by omega)
    have eq : i+2*n+2=i+2*(n+1) := by omega
    simp only [eq] at next
    rw [Nat.succ_mul]
    omega

/-- An interval following a fixed listed point contains only a bounded number
of later points if two successive gaps always span T. -/
theorem localPacking (ys : List Nat) (sorted : ys.Pairwise (· < ·))
    (T D m : Nat) (wide : 2*D<m*T)
    (two : ∀ i (hi : i+2<ys.length), ys[i]+T≤ys[i+2])
    (a : Nat) (ha : a ∈ ys) : (near ys D a).length ≤ 2*m-1 := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  let window := (ys.drop (i+1)).take (2*m-1)
  have sub : near ys D ys[i] ⊆ window := by
    intro y hy
    obtain ⟨inList,gt,lt⟩ : y∈ys ∧ ys[i]<y ∧ y≤ys[i]+2*D := by simpa [near] using hy
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem inList
    have order := List.pairwise_iff_getElem.mp sorted
    have after : i<j := by
      by_cases e : i=j
      · subst j; omega
      · by_cases h : j<i
        · have := order j i hj hi h; omega
        · omega
    have before : j<i+2*m := by
      apply Classical.byContradiction
      intro opp
      have he : i+2*m<ys.length := by omega
      have pack := manyGaps ys T two i m he
      by_cases same : j=i+2*m
      · subst j; omega
      · have := order (i+2*m) j he hj (by omega); omega
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j-(i+1),by simp; omega,?_⟩
    simp [List.getElem_drop,show i+1+(j-(i+1))=j by omega]
  have nd : (near ys D ys[i]).Nodup := sorted.imp (fun hab => Nat.ne_of_lt hab) |>.filter _
  have h := List.Nodup.length_le_of_subset nd sub
  dsimp [window] at h
  simp at h
  omega

#print axioms localPacking
/-- An executable test which is sound for every positive distance, including
distances beyond the interval. -/
def fits (g : Nat) (w : List Bool) :=
  (List.range w.length).all (fun i => decide (pairs true (i+1) w ≤ g))

theorem fits_iff (g : Nat) (w : List Bool) : fits g w = true ↔ Admissible g w := by
  simp only [fits,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro tested d pos
    cases d with
    | zero => omega
    | succ i =>
      by_cases h : i<w.length
      · exact tested i h
      · have := widthAboveCap w (i+1); omega
  · intro ad i _
    exact ad (i+1) (by omega)

/-- Replace the occupancy hypotheses by the two-gap spacing and length
inequalities of the cut construction. The remaining distance bounds still
refer to the actual binary word, not to an abstract histogram. -/
theorem optimaOfSpacedConstruction (w : List Bool) (g b q t h k M : Nat)
    (hh : 16≤h) (hb : 497≤b) (hk : 2*h<k)
    (cut : b=slots q+t) (formula : weight q+q*t=(g+1)+b)
    (width : M+2=(g+1)+2*b) (len : w.length=M+1)
    (ends : w[0]?=some true ∧ w[M]?=some true) (marks : w.count true=(g+1)+b)
    (numHoles : (holes w).length=b-1)
    (span : h*(b-1)≤w.length+1)
    (two : ∀ i (hi : i+2<(holes w).length), (holes w)[i]+(k+1)≤(holes w)[i+2])
    (short : ∀ d, 0<d → d≤3*h → d≤2*b → burden w d<d)
    (middle : ∀ d, 3*h<d → d≤2*b → burden w d+1<d) :
    IsThreshold b (g+1) ∧ IsMinDiameter g (g+b) M := by
  have room : 6*(holes w).length+2*(3*h+1)<w.length := by
    have e : h=6+(h-6) := by omega
    have lower := Nat.mul_le_mul_left (h-6) (show 16≤b-1 by omega)
    have large : 6*(b-1)+(h-6)*(b-1)≤w.length+1 := by
      rw [← Nat.add_mul,← e]; exact span
    rw [numHoles]; rw [Nat.mul_comm (h-6) 16] at lower; omega
  apply optimaOfConstruction w g b q t (3*h) M cut formula width len ends marks room _ short middle
  intro a ha
  have sorted : (holes w).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  exact localPacking (holes w) sorted (k+1) (3*h) 3 (by omega) two a ha

private theorem smallReal (w : List Bool) (g n M : Nat)
    (h : w.length=M+1 ∧ w[0]?=some true ∧ w[M]?=some true ∧ w.count true=n ∧ fits g w=true) :
    Realizes g n M w := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(fits_iff ..).mp h.2.2.2.2⟩

theorem thresholdOne : IsThreshold 1 1 := by
  refine ⟨⟨by decide,1,[true,true],by decide,smallReal _ _ _ _ (by decide)⟩,?_⟩
  rintro c ⟨pos,_⟩; omega

theorem thresholdTwo : IsThreshold 2 1 := by
  refine ⟨⟨by decide,3,[true,false,true,true],by decide,smallReal _ _ _ _ (by decide)⟩,?_⟩
  rintro c ⟨pos,_⟩; omega

theorem bothThree : IsThreshold 3 2 ∧ IsMinDiameter 1 4 6 := by
  constructor
  · refine ⟨⟨by decide,6,[true,true,false,true,false,true,true],by decide,
       smallReal _ _ _ _ (by decide)⟩,?_⟩
    rintro c ⟨_,m,w,eq,ln,_,_,cnt,ad⟩
    have v := thresholdLower w c 3 2 2 ad cnt (by omega) (by decide)
    simp [weight] at v; omega
  · refine ⟨⟨[true,false,true,false,false,true,true],smallReal _ _ _ _ (by decide)⟩,?_⟩
    rintro m w ⟨ln,_,_,cnt,ad⟩
    have v := oneBelowLower w 1 3 2 2 ad cnt (by decide) (by decide)
    omega

#print axioms optimaOfSpacedConstruction
#print axioms bothThree
end Golomb
