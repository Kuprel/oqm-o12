module

public import O12.Main
public import O12.MoreBounds
public import O12.DefsMore

/-!
# The figures quoted for the witness

With `x = 16^{-β}` the slow overlap of the witness is `G x - μ` (`Witness.slow_thermal`). The
bounds of `O12/MoreBounds.lean` on `G` give:

* `|b₂(β)| ≤ 1.0008 |b₂(0)|` for `β ≥ 0`, as `G < 0.55039` on `[0, 1]` and `μ < 1/16`;
* `|b₂(β)| > 1.0007 |b₂(0)|` at `x = 127/128`, as `G (127/128) > 0.550343` and `μ > 3/50`;
* a maximizer exists (`Witness.global_max`); any maximizer has `G x > U2`, so
  `0.992434 < x < 0.992729`, and with `-log (1 - y) = y + y²/2 ± y³/(1 - y)` and
  `log 2 ≈ 0.6931471805` this gives `365 < T_in / T_b < 380`.
-/

open Set O12.DefsMore O12.Witness

@[expose] public noncomputable section

namespace O12.More

theorem slow_zero : slow (thermal E 0) = 11 / 20 - μ := by
  rw [slow_thermal, neg_zero, zero_mul, Real.exp_zero, G_one]

/-- The bound `-log (1 - y) ≤ y + y²/2 + y³/(1 - y)`, and the reverse with `-`. -/
theorem neg_log_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    y + y ^ 2 / 2 - y ^ 3 / (1 - y) ≤ -Real.log (1 - y) ∧
      -Real.log (1 - y) ≤ y + y ^ 2 / 2 + y ^ 3 / (1 - y) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |y| < 1 by rwa [abs_of_nonneg h0]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_nonneg h0] at h
  norm_num at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

theorem log_16 : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

/-- `T_in / T_b` lies between `365` and `380` when `16^{-β}` lies in the window. -/
theorem window {β : ℝ} (hx0 : 496217 / 500000 < Real.exp (-β * Real.log 16))
    (hx1 : Real.exp (-β * Real.log 16) < 992729 / 1000000) : 365 < 1 / β ∧ 1 / β < 380 := by
  have hl := log_pos
  have e : Real.log (Real.exp (-β * Real.log 16)) = -β * Real.log 16 := Real.log_exp _
  have h0 := Real.log_lt_log (by norm_num) hx0
  have h1 := Real.log_lt_log (Real.exp_pos _) hx1
  rw [e] at h0 h1
  have bl := (neg_log_bounds (y := 7566 / 1000000) (by norm_num) (by norm_num)).2
  have bh := (neg_log_bounds (y := 7271 / 1000000) (by norm_num) (by norm_num)).1
  norm_num at bl bh
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  rw [log_16] at h0 h1 hl
  have hβ : 0 < β := by nlinarith
  rw [lt_div_iff₀ hβ, div_lt_iff₀ hβ]
  constructor <;> nlinarith

/-- **The figures quoted for the witness.** -/
theorem witnessFigures : WitnessFigures := by
  refine ⟨nonempty_modeExpansion, fun S => ?_⟩
  obtain ⟨c, hc, hS⟩ := slowOverlap_eq S
  have hμ := μ_lt
  have hμ' := μ_gt
  have hS0 : S.slowOverlap 0 = c * (11 / 20 - μ) := by
    rw [hS, slow_zero, abs_of_pos (by linarith)]
  have hx : ∀ β, 0 ≤ β → 0 < Real.exp (-β * Real.log 16) ∧ Real.exp (-β * Real.log 16) ≤ 1 :=
    fun β hβ => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith [log_pos])⟩
  refine ⟨fun β hβ => ?_, ⟨beta (127 / 128), beta_pos (by norm_num) (by norm_num), ?_⟩,
    ?_, fun β hβ hmax => ?_⟩
  · obtain ⟨h0, h1⟩ := hx β hβ
    have hG := G_lt_A h0.le h1
    have hG0 := G_nonneg h0
    rw [hS, hS0, slow_thermal, ← mul_assoc, mul_comm _ c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [abs_le]
    constructor <;> linarith
  · rw [hS0, hS, slow_beta (by norm_num), abs_of_pos (by linarith [G_127]), ← mul_assoc,
      mul_comm _ c, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hc
    linarith [G_127]
  · obtain ⟨β, h0, -, h⟩ := global_max S
    exact ⟨β, h0, h⟩
  · obtain ⟨h0, h1⟩ := hx β hβ
    have hm := hmax (beta (99257 / 100000)) (beta_pos (by norm_num) (by norm_num)).le
    rw [hS, hS, slow_beta (by norm_num), slow_thermal] at hm
    have hm' := le_of_mul_le_mul_left hm hc
    have hxc := G_xc
    have hU : (55 / 100 : ℝ) < U2 := by norm_num [U2]
    have hG0 := G_nonneg h0
    have hG : U2 < G (Real.exp (-β * Real.log 16)) := by
      rw [abs_of_pos (by linarith)] at hm'
      rcases le_abs.1 hm' with h | h <;> linarith
    apply window
    · by_contra h
      exact absurd hG (not_lt.2 (G_lt_left h0.le (not_lt.1 h)).le)
    · by_contra h
      exact absurd hG (not_lt.2 (G_lt_right (not_lt.1 h) h1).le)

end O12.More
