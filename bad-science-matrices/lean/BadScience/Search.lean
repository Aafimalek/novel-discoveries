import BadScience.RealBound

namespace BadScience

def Stable (ps : List Vertex) (hit : Vertex → Bool) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, leOct q.s p.s = true → hit q = true → hit p = true

private lemma stable_sub {xs ys : List Vertex} {hit : Vertex → Bool}
    (h : Stable xs hit) (sub : ∀ p ∈ ys, p ∈ xs) : Stable ys hit :=
  fun p hp q hq => h p (sub p hp) q (sub q hq)

private lemma drop_filter (ps : List Vertex) (p : Vertex) (hit : Vertex → Bool)
    (hs : Stable (p::ps) hit) (hn : hit p = false) :
    (ps.filter (fun q => !(leOct q.s p.s))).filter hit = ps.filter hit := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro q hq
  cases he : hit q with
  | false => simp
  | true =>
    have h : leOct q.s p.s = false := by
      cases hh : leOct q.s p.s with
      | false => rfl
      | true =>
        have := hs p (by simp) q (by simp [hq]) hh he
        simp_all
    simp [h]

theorem search_sound (w : Fin 8 → ℝ) (hu : ∑ i, w i ^ 2 = 1) (hit : Vertex → Bool)
    (fuel : ℕ) (ps : List Vertex) (m : ℕ) (z : Oct)
    (hs : Stable ps hit) (cap : m+(ps.filter hit).length ≤ 47)
    (cert : check fuel ps m z = true) :
    score w z + ((ps.filter hit).map (fun p => score w p.v)).sum ≤
      line (m + (ps.filter hit).length) := by
  induction fuel generalizing ps m z with
  | zero =>
    change (m == 47 && within m z) = true at cert
    simp only [Bool.and_eq_true, beq_iff_eq] at cert
    have he : ps.filter hit = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he] using score_le_line w hu z m cert.2
  | succ f ih =>
    cases ps with
    | nil => simpa using score_le_line w hu z m cert
    | cons p ps =>
      by_cases full : m = 47
      · have c : within m z = true := by simpa [check,full] using cert
        have he : (p::ps).filter hit = [] := List.length_eq_zero_iff.mp (by omega)
        simpa [he] using score_le_line w hu z m c
      · simp [check, full] at cert
        have sub : Stable ps hit := stable_sub hs (by simp_all)
        cases hp : hit p with
        | false =>
          let qs := ps.filter (fun q => !(leOct q.s p.s))
          have eqf : qs.filter hit = ps.filter hit := drop_filter ps p hit hs hp
          have sub' : Stable qs hit := stable_sub sub (by
            intro x hx; exact (List.mem_filter.mp hx).1)
          have cc : m + (qs.filter hit).length ≤ 47 := by
            rw [eqf]; simpa [List.filter_cons,hp] using cap
          have H := ih qs m z sub' cc cert.1
          rw [eqf] at H
          simpa [List.filter_cons,hp] using H
        | true =>
          have cc : m+1+(ps.filter hit).length ≤ 47 := by
            simp [hp] at cap
            omega
          have H := ih ps (m+1) (plus z p.v) sub cc cert.2
          rw [score_plus] at H
          simpa [List.filter_cons,hp, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
            add_assoc] using H

end BadScience
