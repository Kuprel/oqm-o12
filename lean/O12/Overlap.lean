module

public import O12.Spectrum

/-!
# The slow overlap of thermal states as a function of the temperature

With `x = 16 ^ (-β)` the overlap of the thermal state with the slow mode of the witness is
`f · Π(β) = G x - μ`, where `G x = (x + 2/3 x² + 8/15 x⁶⁴) / (1 + x + x² + x⁶⁴)` (`slow_thermal`).
Exact arithmetic gives `G 1 < G (1023/1024) < G (127/128)`; the overlap is `0` at the bath
temperature `β = 1` and at most `1/8` beyond it. So `|f · Π(β)|` is not monotone between `β = 0`
and `β = 1` (`exists_pair`), and its maximum over all `β ≥ 0` is attained at a point strictly
between them (`exists_max`).
-/

open Matrix Finset Set

@[expose] public noncomputable section

namespace O12.Witness

/-- The mean of `g = (0, 1, 2/3, 8/15)` in the thermal state with `x = exp (-β log 16)`. -/
def G (x : ℝ) : ℝ := (x + 2 / 3 * x ^ 2 + 8 / 15 * x ^ 64) / (1 + x + x ^ 2 + x ^ 64)

/-- The slow overlap of a thermal state in closed form. -/
theorem slow_thermal (β : ℝ) :
    slow (thermal E β) = G (Real.exp (-β * Real.log 16)) - μ := by
  simp only [slow_apply, thermal, exp_E, Fin.sum_univ_four, level, Matrix.cons_val, pow_zero,
    pow_one, G]
  have h := Real.exp_pos (-β * Real.log 16)
  generalize Real.exp (-β * Real.log 16) = x at h ⊢
  have h2 : 1 + x + x ^ 2 + x ^ 64 ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, eq_div_iff h2]
  field_simp
  ring

/-! ### Values -/

/-- The value at infinite temperature, `x = 1`. -/
theorem G_one : G 1 = 11 / 20 := by
  norm_num [G]

theorem G_hot : 11 / 20 < G (1023 / 1024) := by
  norm_num [G]

/-- The colder of the two states, `x = 127/128`, has the larger mean. -/
theorem G_warm : G (1023 / 1024) < G (127 / 128) := by
  norm_num [G]

theorem G_nonneg {x : ℝ} (h : 0 < x) : 0 ≤ G x := by
  unfold G
  positivity

theorem G_le {x : ℝ} (h : 0 < x) (h1 : x ≤ 1 / 16) : G x ≤ 1 / 8 := by
  have h2 : x ^ 2 ≤ 1 / 256 := by
    calc x ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ h.le h1 2
      _ = 1 / 256 := by norm_num
  have h3 : x ^ 64 ≤ x ^ 2 := pow_le_pow_of_le_one h.le (by linarith) (by norm_num)
  have h4 : 0 < x ^ 2 := by positivity
  have h5 : 0 < x ^ 64 := by positivity
  rw [G, div_le_iff₀ (by positivity)]
  linarith

/-! ### Inverse temperatures -/

/-- The inverse temperature with `exp (-β log 16) = x`. -/
def beta (x : ℝ) : ℝ := -Real.log x / Real.log 16

theorem exp_beta {x : ℝ} (hx : 0 < x) : Real.exp (-beta x * Real.log 16) = x := by
  rw [beta, neg_mul, div_mul_cancel₀ _ log_pos.ne', neg_neg, Real.exp_log hx]

theorem beta_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < beta x :=
  div_pos (neg_pos.2 (Real.log_neg h0 h1)) log_pos

theorem beta_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : beta y < beta x :=
  div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hx h)) log_pos

theorem beta_lt_one {x : ℝ} (h : 1 / 16 < x) : beta x < 1 := by
  have h1 : beta (1 / 16) = 1 := by
    rw [beta, one_div, Real.log_inv, neg_neg, div_self log_pos.ne']
  rw [← h1]
  exact beta_lt (by norm_num) h

theorem slow_beta {x : ℝ} (hx : 0 < x) : slow (thermal E (beta x)) = G x - μ := by
  rw [slow_thermal, exp_beta hx]

/-! ### The maximum -/

/-- There are two states hotter than the bath of which the hotter one has the smaller slow
overlap. -/
theorem exists_pair : ∃ β₁ β₂, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < 1 ∧
    |slow (thermal E β₁)| < |slow (thermal E β₂)| := by
  refine ⟨beta (1023 / 1024), beta (127 / 128), beta_pos (by norm_num) (by norm_num),
    beta_lt (by norm_num) (by norm_num), beta_lt_one (by norm_num), ?_⟩
  have h1 := G_hot
  have h2 := G_warm
  have h3 := μ_lt
  rw [slow_beta (by norm_num), slow_beta (by norm_num), abs_of_pos (by linarith),
    abs_of_pos (by linarith)]
  linarith

theorem differentiable_slow : Differentiable ℝ fun β => slow (thermal E β) := by
  simp only [slow_thermal, G]
  refine (Differentiable.div (by fun_prop) (by fun_prop) fun β => ?_).sub_const μ
  positivity

/-- Beyond the bath's inverse temperature the slow overlap is at most `1/8`. -/
theorem abs_slow_le {β : ℝ} (h : 1 ≤ β) : |slow (thermal E β)| ≤ 1 / 8 := by
  have h1 : Real.exp (-β * Real.log 16) ≤ 1 / 16 := by
    rw [← exp_one]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) log_pos.le)
  have h2 := G_nonneg (Real.exp_pos (-β * Real.log 16))
  have h3 := G_le (Real.exp_pos _) h1
  rw [slow_thermal, abs_le]
  constructor <;> linarith [μ_gt, μ_lt]

/-- Over all `β ≥ 0`, the slow overlap is largest at a point strictly between `0` and the bath's
inverse temperature `1`. -/
theorem exists_max : ∃ c, 0 < c ∧ c < 1 ∧ 0 < slow (thermal E c) ∧
    ∀ β, 0 ≤ β → |slow (thermal E β)| ≤ slow (thermal E c) := by
  obtain ⟨c, ⟨h0, h1⟩, hc⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    differentiable_slow.continuous.abs.continuousOn
  have hb : beta (127 / 128) ∈ Icc (0 : ℝ) 1 :=
    ⟨(beta_pos (by norm_num) (by norm_num)).le, (beta_lt_one (by norm_num)).le⟩
  have h2 : 11 / 20 - μ < |slow (thermal E c)| := by
    have h3 : |slow (thermal E (beta (127 / 128)))| ≤ |slow (thermal E c)| := hc hb
    rw [slow_beta (by norm_num)] at h3
    linarith [le_abs_self (G (127 / 128) - μ), G_hot, G_warm]
  have h3 := μ_lt
  have h4 : |slow (thermal E c)| = slow (thermal E c) := by
    refine abs_of_nonneg (le_of_not_gt fun h => ?_)
    rw [abs_of_neg h, slow_thermal] at h2
    linarith [G_nonneg (Real.exp_pos (-c * Real.log 16))]
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [slow_thermal, neg_zero, zero_mul, Real.exp_zero, G_one, abs_of_pos (by linarith)] at h2
    exact lt_irrefl _ h2
  have c1 : c ≠ 1 := by
    rintro rfl
    rw [slow_thermal_one, abs_zero] at h2
    linarith
  rw [h4] at h2
  refine ⟨c, lt_of_le_of_ne h0 c0.symm, lt_of_le_of_ne h1 c1, by linarith, fun β hβ => ?_⟩
  rw [← h4]
  rcases le_total β 1 with h | h
  · exact hc ⟨hβ, h⟩
  · linarith [abs_slow_le h]

end O12.Witness
