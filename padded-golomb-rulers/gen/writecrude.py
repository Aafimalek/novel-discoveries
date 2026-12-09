"""Write Crude.lean: the uniform bound for d >= 264 h (Q = d/(12h) >= 22)."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from famgen import phases

OUT = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'Crude.lean')
HEAD = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'crude_head.lean')


def per_parity(eta):
    B, S, N, (Bn, Sn, Nn, Len, X) = phases(eta)
    R = "(h-1)" if eta == 0 else "h"
    out = []
    spikes, downs, ups = [], [], []
    for v in range(4):
        for w in range(4):
            cv, cw = S[v].c, S[w].c
            if cv == cw: spikes.append((v, w))
            elif cv == cw + 1: downs.append((v, w))
            else: ups.append((v, w))
    for (v, w) in spikes:
        out.append(f"""theorem spkUniq{X}_{v}_{w} (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : {Bn} h r {v} + d = {Bn} h r {w} + ℓ * {Sn} h r {v})
    (c' : {Bn} h r' {v} + d = {Bn} h r' {w} + ℓ * {Sn} h r' {v}) : False := by
  have e : {Sn} h r' {v} = {Sn} h r {v} + 2 * (r' - r) := by simp only [{Sn}]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [{Bn}] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spk{X}_{v}_{w} (h d ℓ : Nat) (hd : 0 < d) : FW{X} h d {v} {w} ℓ ≤ h - ℓ := by
  unfold FW{X}
  refine Nat.le_trans (famEq (fun r => {Bn} h r {v}) (fun r => {Sn} h r {v}) (fun r => {Nn} r {v})
    (fun r => {Bn} h r {w}) (fun r => {Nn} r {w}) d ℓ {R}) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniq{X}_{v}_{w} h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [{Nn}]; omega
""")
    for (v, w) in downs + ups:
        down = (v, w) in downs
        if down:
            hs = f"{Sn} h r {v} = {Sn} h r {w} + 1"
            lem = "lsum_labelW_down"
        else:
            hs = f"{Sn} h r {w} = {Sn} h r {v} + 1"
            lem = "lsum_labelW_up"
        out.append(f"""theorem ns{X}_{v}_{w} (h d L₀ m : Nat) : lsum (fun ℓ => FW{X} h d {v} {w} ℓ) L₀ m ≤ {R} := by
  unfold FW{X}
  rw [← rsum_lsum (fun r ℓ => labelW ({Bn} h r {v}) ({Sn} h r {v}) ({Nn} r {v}) ({Bn} h r {w})
    ({Sn} h r {w}) ({Nn} r {w}) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) {R} (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one {R}))
  have hs : {hs} := by simp only [{Sn}]; omega
  try dsimp only
  rw [hs]
  exact {lem} _ _ _ _ _ _ _ _ (by simp only [{Nn}, {Sn}]; omega)
""")
    for v in range(4):
        for w in range(4):
            kap = S[v].c - S[w].c + 2
            out.append(f"""theorem adj{X}_{v}_{w} (h d L₀ m : Nat) : lsum (fun σ => FA{X} h d {v} {w} σ) L₀ m ≤ {R} := by
  unfold FA{X}
  rw [← rsum_lsum (fun r σ => labelA ({Bn} h r {v}) ({Sn} h r {v}) ({Nn} r {v}) ({Len} h r + {Bn} h (r-1) {w})
    ({Sn} h (r-1) {w}) ({Nn} (r-1) {w}) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) {R} (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one {R}))
  try dsimp only
  have hk : {Sn} h r {v} - {Sn} h (r-1) {w} = {kap} := by simp only [{Sn}]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [{Sn}]; omega) (by simp only [{Sn}]; omega)
  rw [hk]; simp only [{Nn}, {Sn}]; omega
""")
    return out, spikes, downs + ups


def main_odd(spikes, others):
    lines = ["""/-- **Odd rows, `d ≥ 264 h`.** -/
theorem crudeO (h d : Nat) (hh : 60 ≤ h) (lo : 264 * h ≤ d) (top : 2 * d < (2*h+2)*(2*h+3)) :
    rowsPairBound false h d + bnd false h d + 1 < d := by
  have hd : 0 < d := by omega
  have q0 : d / (12*h) * (12*h) ≤ d := Nat.div_mul_le_self d (12*h)
  have q1 : d < d / (12*h) * (12*h) + 12*h := Nat.lt_div_mul_add (by omega)
  have q2 : 22 ≤ d / (12*h) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize d / (12*h) = Q at q0 q1 q2
  obtain ⟨p, rfl⟩ : ∃ p, Q = p + 1 := ⟨Q - 1, by omega⟩
  have eQ : (p + 1) * (12*h) = 12*(p*h) + 12*h := by grind
  rw [eQ] at q0 q1
  -- the distance stays below 2h² + 5h + 3, so 6(p+1) ≤ h + 2
  have hup : 6*p + 4 ≤ h := by
    apply Classical.byContradiction; intro c
    have m := Nat.mul_le_mul_left (4*h) (show h + 3 ≤ 6*(p+1) by omega)
    have e1 : 4*h*(6*(p+1)) = 24*(p*h) + 24*h := by grind
    have e2 : 4*h*(h+3) = 4*(h*h) + 12*h := by grind
    have e3 : (2*h+2)*(2*h+3) = 4*(h*h) + 10*h + 6 := by grind
    omega
  obtain ⟨e, rfl⟩ : ∃ e, h = e + (2*p+1) := ⟨h - (2*p+1), by omega⟩
  have hW : ∀ r, 1 ≤ r → r ≤ e + (2*p+1) - 1 →
      d + 3*(e + (2*p+1)) + 3 + 2*r < (2*p+1 + (p+6)) * (4*(e + (2*p+1)) + 3 + 2*r) ∧
      (2*p+1 = 0 ∨ 3*(e + (2*p+1)) + 2 + r + (2*p+1)*(4*(e + (2*p+1)) + 4 + 2*r) ≤ d) := by
    intro r h1 h2
    have x1 : (2*p+1 + (p+6)) * (4*(e + (2*p+1)) + 3 + 2*r) =
        12*(p*(e + (2*p+1))) + 28*(e + (2*p+1)) + 9*p + 21 + (3*p+7)*(2*r) := by grind
    have m1 : 2*r ≤ (3*p+7)*(2*r) := Nat.le_mul_of_pos_left _ (by omega)
    have m2 := Nat.mul_le_mul_left (2*p+1) (show 4*(e + (2*p+1)) + 4 + 2*r ≤ 6*(e + (2*p+1)) + 2 by omega)
    have x2 : (2*p+1) * (6*(e + (2*p+1)) + 2) = 12*(p*(e + (2*p+1))) + 6*(e + (2*p+1)) + 4*p + 2 := by grind
    exact ⟨by omega, Or.inr (by omega)⟩
  have hA : ∀ r, 2 ≤ r → r ≤ e + (2*p+1) - 1 →
      d + 3*(e + (2*p+1)) + 2 + r < (0 + (3*p+7)) * (4*(e + (2*p+1)) + 1 + 2*r) ∧
      (0 = 0 ∨ 0*(4*(e + (2*p+1)) + 4 + 2*r) + 4*(e + (2*p+1)) + 2 + 2*r ≤ d) := by
    intro r h1 h2
    have x1 : (0 + (3*p+7)) * (4*(e + (2*p+1)) + 1 + 2*r) =
        12*(p*(e + (2*p+1))) + 28*(e + (2*p+1)) + 3*p + 7 + (3*p+7)*(2*r) := by grind
    have m1 : 2*r ≤ (3*p+7)*(2*r) := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨by omega, Or.inl rfl⟩
  have xf : (3*p+6) * (4*(e + (2*p+1)) + 4) = 12*(p*(e + (2*p+1))) + 24*(e + (2*p+1)) + 12*p + 24 := by grind
  have hp := rowsPair_le_famO (e + (2*p+1)) d (2*p+1) (p+6) 0 (3*p+7) (3*p+6) hd hW hA
    (farBoundO (e + (2*p+1)) d (3*p+6) (by omega))
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reduceAdd] at hp
  unfold farO at hp"""]
    lines += footer('O', spikes, others, "2*p+1", "p+6", "0", "3*p+7", "e + (2*p+1)", "(e + (2*p+1) - 1)",
                    "(2*(e + (2*p+1))+1)", "3*p+6")
    return "\n".join(lines)


def main_even(spikes, others):
    lines = ["""/-- **Even rows, `d ≥ 264 h`.** -/
theorem crudeE (h d : Nat) (hh : 60 ≤ h) (lo : 264 * h ≤ d) (top : 2 * d < (2*h+3)*(2*h+4)) :
    rowsPairBound true h d + bnd true h d + 1 < d := by
  have hd : 0 < d := by omega
  have q0 : d / (12*h) * (12*h) ≤ d := Nat.div_mul_le_self d (12*h)
  have q1 : d < d / (12*h) * (12*h) + 12*h := Nat.lt_div_mul_add (by omega)
  have q2 : 22 ≤ d / (12*h) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize d / (12*h) = Q at q0 q1 q2
  obtain ⟨p, rfl⟩ : ∃ p, Q = p + 1 := ⟨Q - 1, by omega⟩
  have eQ : (p + 1) * (12*h) = 12*(p*h) + 12*h := by grind
  rw [eQ] at q0 q1
  -- the distance stays below 2h² + 7h + 6, so 6(p+1) ≤ h + 3
  have hup : 6*p + 3 ≤ h := by
    apply Classical.byContradiction; intro c
    have m := Nat.mul_le_mul_left (4*h) (show h + 4 ≤ 6*(p+1) by omega)
    have e1 : 4*h*(6*(p+1)) = 24*(p*h) + 24*h := by grind
    have e2 : 4*h*(h+4) = 4*(h*h) + 16*h := by grind
    have e3 : (2*h+3)*(2*h+4) = 4*(h*h) + 14*h + 12 := by grind
    omega
  obtain ⟨e, rfl⟩ : ∃ e, h = e + 2*p := ⟨h - 2*p, by omega⟩
  have hW : ∀ r, 1 ≤ r → r ≤ e + 2*p →
      d + 3*(e + 2*p) + 3 + 3*r < (2*p + (p+7)) * (4*(e + 2*p) + 4 + 2*r) ∧
      (2*p = 0 ∨ 3*(e + 2*p) + 3 + 2*r + 2*p*(4*(e + 2*p) + 5 + 2*r) ≤ d) := by
    intro r h1 h2
    have x1' : (2*p + (p+7)) * (4*(e + 2*p) + 4 + 2*r) = (2*p + (p+7)) * (4*(e + 2*p) + 4) + (2*p + (p+7)) * (2*r) := by grind
    have x1'' : (2*p + (p+7)) * (2*r) ≥ 3*r := by
      have := Nat.mul_le_mul_right (2*r) (show 2 ≤ 2*p + (p+7) by omega); omega
    have x1''' : (2*p + (p+7)) * (4*(e + 2*p) + 4) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 12*p + 28 := by grind
    have m2 := Nat.mul_le_mul_left (2*p) (show 4*(e + 2*p) + 5 + 2*r ≤ 6*(e + 2*p) + 5 by omega)
    have x2 : 2*p * (6*(e + 2*p) + 5) = 12*(p*(e + 2*p)) + 10*p := by grind
    exact ⟨by omega, Or.inr (by omega)⟩
  have hA : ∀ r, 2 ≤ r → r ≤ e + 2*p →
      d + 4*(e + 2*p) + 4 + 3*r < (0 + (3*p+7)) * (4*(e + 2*p) + 2 + 2*r) ∧
      (0 = 0 ∨ 0*(4*(e + 2*p) + 5 + 2*r) + 3*(e + 2*p) + 3*r + 3 ≤ d) := by
    intro r h1 h2
    have x1 : (0 + (3*p+7)) * (4*(e + 2*p) + 2 + 2*r) = (3*p+7) * (4*(e + 2*p) + 2) + (3*p+7) * (2*r) := by grind
    have x1' : (3*p+7) * (2*r) ≥ 3*r + 4 := by
      have := Nat.mul_le_mul_right (2*r) (show 7 ≤ 3*p+7 by omega); omega
    have x1'' : (3*p+7) * (4*(e + 2*p) + 2) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 6*p + 14 := by grind
    exact ⟨by omega, Or.inl rfl⟩
  have xf : (3*p+7) * (4*(e + 2*p) + 5) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 15*p + 35 := by grind
  have hp := rowsPair_le_famE (e + 2*p) d (2*p) (p+7) 0 (3*p+7) (3*p+7) hd hW hA
    (farBoundE (e + 2*p) d (3*p+7) (by omega))
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reduceAdd] at hp
  unfold farE at hp"""]
    lines += footer('E', spikes, others, "2*p", "p+7", "0", "3*p+7", "e + 2*p", "(e + 2*p)",
                    "(2*(e + 2*p)+1+1)", "3*p+7")
    return "\n".join(lines)


def footer(X, spikes, others, L0W, mW, L0A, mA, H, R, K, A):
    out = []
    for (v, w) in others:
        out.append(f"  have n{v}{w} := ns{X}_{v}_{w} ({H}) d ({L0W}) ({mW})")
    for (v, w) in spikes:
        out.append(f"  have s{v}{w} := lsum_le_mul (fun ℓ => FW{X} ({H}) d {v} {w} ℓ) ({L0W}) ({mW}) e"
                   f" (fun ℓ h1 _ => Nat.le_trans (spk{X}_{v}_{w} ({H}) d ℓ hd) (by omega))")
    for v in range(4):
        for w in range(4):
            out.append(f"  have a{v}{w} := adj{X}_{v}_{w} ({H}) d ({L0A}) ({mA})")
    out += [f"  have xs : ({mW}) * e = p*e + {mW.split('+')[1]}*e := by grind",
            f"  have xa : 2*({A})*({A}) = 18*(p*p) + {12*int(A.split('+')[1])}*p + {2*int(A.split('+')[1])**2} := by grind",
            f"  have xh : p*({H}) = p*e + {'2' if X == 'O' else '2'}*(p*p) + {'p' if X == 'O' else '0'} := by grind",
            "  have pe1 : 21*e ≤ p*e := Nat.mul_le_mul_right e (by omega)",
            "  have pp1 : 21*p ≤ p*p := Nat.mul_le_mul_right p (by omega)",
            f"  have bk : d < (6*p+12) * {K} := by",
            f"    have : (6*p+12) * {K} = 12*(p*({H})) + 24*({H}) + {'6*p + 12' if X == 'O' else '12*p + 24'} := by grind",
            "    omega",
            f"  have c1 : d / {K} ≤ 6*p+11 := div_le_of _ _ _ (by omega) bk",
            f"  have c2 : (d - {K}) / ({K} + 1) ≤ 6*p+11 := div_le_of _ _ _ (by omega)",
            f"    (by have : (6*p+11+1) * ({K} + 1) = (6*p+12) * {K} + (6*p+12) := by grind",
            "        omega)",
            f"  have hB : (if d % {K} = 0 then ({K} - 3) - d / {K} else 0) ≤ 2*({H}) := by",
            f"    generalize d / {K} = q; split <;> omega",
            "  unfold bnd",
            "  simp only [cutoff, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]",
            f"  generalize d / {K} = Q1 at c1 hB ⊢",
            f"  generalize (if d % {K} = 0 then ({K} - 3) - Q1 else 0) = BB at hB ⊢",
            f"  generalize (d - {K}) / ({K} + 1) = Q2 at c2 ⊢",
            "  omega",
            ""]
    return out


def main():
    head = open(HEAD, encoding='utf-8').read()
    body = []
    oO, spO, otO = per_parity(0)
    oE, spE, otE = per_parity(1)
    body += oO + oE
    body.append(main_odd(spO, otO))
    body.append("#print axioms crudeO\n")
    body.append(main_even(spE, otE))
    body.append("#print axioms crudeE\n\nend Golomb.AW\n")
    open(OUT, 'w', encoding='utf-8', newline='\n').write(head + "\n".join(body))


if __name__ == '__main__':
    main()
