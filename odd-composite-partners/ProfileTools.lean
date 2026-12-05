module

public import Bounds

public section
namespace CompositePartners

/-- A compact table gives one proper divisor for each eligible odd shift. -/
theorem certify_cover (B e : ℕ) (fac : Array ℕ)
    (cert : ∀ i : Fin (B+1), let c := i.val
      c % 2 = 1 → 1 < c → ¬ Nat.Prime c →
      let d := 2^e-c
      let f := fac[c/2]?.getD 0
      1 < f ∧ f < d ∧ d % f = 0 ∧ d ≠ c ∧ d % 2 = 1 ∧ c+d = 2^e) : Covers B e := by
  intro c hB ho h1 hp
  obtain ⟨hf,hlt,hd,hne,hodd,hs⟩ := cert ⟨c,by omega⟩ ho h1 hp
  refine ⟨hf.trans hlt, hne, hodd, ?_, hs⟩
  intro p
  exact (p.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).elim hf.ne' hlt.ne

theorem prime_obstruction {e B c : ℕ} (hc : c ≤ B) (ho : c % 2 = 1) (h1 : 1 < c)
    (hcomp : ¬ Nat.Prime c) (hp : Nat.Prime (2 ^ e - c)) : ¬ Covers B e :=
  fun h ↦ (h c hc ho h1 hcomp).2.2.2.1 hp

/-- A previous minimum excludes all smaller exponents; one obstruction per intervening
exponent and one upper-end construction establish the entire next plateau. -/
theorem next_interval {A lo hi prev target B : ℕ} (hprev : IsLeast {e | Covers A e} prev)
    (hA : A ≤ lo) (good : Covers hi target)
    (fail : ∀ e, prev ≤ e → e < target → ¬ Covers lo e)
    (hlo : lo ≤ B) (hhi : B ≤ hi) : IsLeast {e | Covers B e} target := by
  refine ⟨restrict hhi good, ?_⟩
  intro e he
  have hl := restrict hlo he
  have h := hprev.2 (restrict hA hl)
  exact le_of_not_gt (fun hlt ↦ fail e h hlt hl)

end CompositePartners
