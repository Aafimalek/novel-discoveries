import BadScience.Search
import BadScience.Certificate
namespace BadScience

private lemma by_parts (w : Fin 8 → ℝ) (x : Oct) :
    score w x = (w 0) * ((suffix x).a : ℝ) +
    (w 1 - w 0) * ((suffix x).b : ℝ) +
    (w 2 - w 1) * ((suffix x).c : ℝ) +
    (w 3 - w 2) * ((suffix x).d : ℝ) +
    (w 4 - w 3) * ((suffix x).e : ℝ) +
    (w 5 - w 4) * ((suffix x).f : ℝ) +
    (w 6 - w 5) * ((suffix x).g : ℝ) +
    (w 7 - w 6) * ((suffix x).h : ℝ) := by
  simp [score, coords, suffix, Fin.sum_univ_succ]
  ring

private lemma score_mono (w : Fin 8 → ℝ) (hw : Monotone w) (h0 : 0 ≤ w 0)
    (x y : Oct) (h : leOct (suffix x) (suffix y) = true) : score w x ≤ score w y := by
  simp only [leOct, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩
  rw [by_parts w x, by_parts w y]
  have hd0 : 0 ≤ w 1 - w 0 := sub_nonneg.mpr (hw (by decide : (0 : Fin 8) ≤ 1))
  have hd1 : 0 ≤ w 2 - w 1 := sub_nonneg.mpr (hw (by decide : (1 : Fin 8) ≤ 2))
  have hd2 : 0 ≤ w 3 - w 2 := sub_nonneg.mpr (hw (by decide : (2 : Fin 8) ≤ 3))
  have hd3 : 0 ≤ w 4 - w 3 := sub_nonneg.mpr (hw (by decide : (3 : Fin 8) ≤ 4))
  have hd4 : 0 ≤ w 5 - w 4 := sub_nonneg.mpr (hw (by decide : (4 : Fin 8) ≤ 5))
  have hd5 : 0 ≤ w 6 - w 5 := sub_nonneg.mpr (hw (by decide : (5 : Fin 8) ≤ 6))
  have hd6 : 0 ≤ w 7 - w 6 := sub_nonneg.mpr (hw (by decide : (6 : Fin 8) ≤ 7))
  gcongr

noncomputable def hit (w : Fin 8 → ℝ) (p : Vertex) : Bool := decide (threshold < score w p.v)

private lemma suffix_correct (p : Vertex) (hp : p ∈ board) : p.s = suffix p.v := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hp
  rfl

theorem small_sorted (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1)
    (sorted : Monotone w) (pos : 0 ≤ w 0) (cap : (board.filter (hit w)).length ≤ 47) :
    (((board.filter (hit w)).map (fun p => score w p.v)).sum) ≤
      line (board.filter (hit w)).length := by
  have stable : Stable board (hit w) := by
    intro p hp q hq h hhit
    rw [suffix_correct p hp, suffix_correct q hq] at h
    simp only [hit, decide_eq_true_eq] at hhit ⊢
    exact lt_of_lt_of_le hhit (score_mono w sorted pos _ _ h)
  simpa [score_zero] using search_sound w unit (hit w) 257 board 0 zero stable (by simpa using cap) finite_check
end BadScience
