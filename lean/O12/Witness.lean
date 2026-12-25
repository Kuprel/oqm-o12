module

public import O12.Defs

/-!
# The four-level witness: energies, rates and triplets

The witness of the Omega Institute (trureturing pull request #17892), with `βb = 1` and energies
`0, 1, 2, 64` in units of `log 16`, so that the Boltzmann weights are `1, 1/16, 1/256, r` with
`r = 16⁻⁶⁴`. This file defines the rates and proves that they are positive, obey detailed balance,
and violate both inequalities of Eq. (3) for each of the four triplets.
-/

open Matrix Finset

@[expose] public noncomputable section

namespace O12.Witness

/-- The energy levels in units of `log 16`. -/
def level : Fin 4 → ℕ := ![0, 1, 2, 64]

/-- The energies `0, log 16, 2 log 16, 64 log 16`. -/
def E : Fin 4 → ℝ := fun i => level i * Real.log 16

/-- The Boltzmann weight `r = 16⁻⁶⁴` of the highest level. -/
def r : ℝ := (1 / 16) ^ 64

/-- The Boltzmann weights `exp (-E i)` at the bath temperature. -/
def w : Fin 4 → ℝ := ![1, 1 / 16, 1 / 256, r]

/-- The vector `g = (0, 1, 2/3, 8/15)`. The slow mode will have the left eigenvector `g - μ`. -/
def g : Fin 4 → ℝ := ![0, 1, 2 / 3, 8 / 15]

/-- The mean of `g` in the thermal state at the bath temperature. -/
def μ : ℝ := (∑ i, w i * g i) / ∑ i, w i

/-- The rate from level `1` to level `0`. -/
def a01 : ℝ := 47 / 48 - μ - 112 / 25 * r

/-- The rate from level `2` to level `0`. -/
def a02 : ℝ := 3 / 2 - 3 / 2 * μ - 128 / 25 * r

/-- The rate from level `3` to level `0`. -/
def a03 : ℝ := 31 / 20 - 15 / 8 * μ

/-- The transition rates: `rate i j` is the rate from level `j` to level `i`. The entries above the
diagonal are the downward rates; the upward ones follow from detailed balance. -/
def rate : Fin 4 → Fin 4 → ℝ :=
  ![![0, a01, a02, a03],
    ![a01 / 16, 0, 1, 3 / 5],
    ![a02 / 256, 1 / 16, 0, 1 / 10],
    ![a03 * r, 48 / 5 * r, 128 / 5 * r, 0]]

/-! ### The numbers `r`, `μ` and the three long rates -/

theorem r_pos : 0 < r := by
  unfold r
  positivity

theorem r_lt : r < 1 / 10 ^ 6 := by
  unfold r
  norm_num

/-- The mean `μ` as an explicit fraction. -/
theorem μ_formula : μ = (25 / 384 + 8 / 15 * r) / (273 / 256 + r) := by
  simp only [μ, Fin.sum_univ_four, w, g, Matrix.cons_val]
  congr 1 <;> ring

theorem μ_eq : μ * (273 / 256 + r) = 25 / 384 + 8 / 15 * r := by
  rw [μ_formula]
  exact div_mul_cancel₀ _ (by linarith [r_pos])

theorem μ_gt : 3 / 50 < μ := by
  rw [μ_formula, lt_div_iff₀ (by linarith [r_pos])]
  linarith [r_pos]

theorem μ_lt : μ < 1 / 16 := by
  rw [μ_formula, div_lt_iff₀ (by linarith [r_pos])]
  linarith [r_pos, r_lt]

theorem a01_gt : 229 / 250 < a01 := by
  unfold a01
  linarith [μ_lt, r_lt]

theorem a02_gt : 7 / 5 < a02 := by
  unfold a02
  linarith [μ_lt, r_lt]

theorem a03_gt : 7 / 5 < a03 := by
  unfold a03
  linarith [μ_lt]

theorem a02_lt : a02 < 3 / 2 := by
  unfold a02
  linarith [μ_gt, r_pos]

theorem a03_lt : a03 < 36 / 25 := by
  unfold a03
  linarith [μ_gt]

/-! ### Energies and weights -/

theorem log_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)

theorem strictMono_level : StrictMono level := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [level]

/-- The energies are strictly increasing. -/
theorem strictMono_E : StrictMono E := fun _ _ h =>
  mul_lt_mul_of_pos_right (Nat.cast_lt.2 (strictMono_level h)) log_pos

/-- No two levels are nearly degenerate: with `βb = 1`, every gap is at least `log 16 ≈ 2.77`. -/
theorem gap (i j : Fin 4) (h : i < j) : Real.log 16 ≤ E j - E i := by
  have h1 : (level i : ℝ) + 1 ≤ level j := by exact_mod_cast strictMono_level h
  have h2 := mul_le_mul_of_nonneg_right h1 log_pos.le
  unfold E
  linarith

/-- The unnormalized Boltzmann factors are powers of `x = exp (-β log 16)`. -/
theorem exp_E (β : ℝ) (i : Fin 4) :
    Real.exp (-β * E i) = Real.exp (-β * Real.log 16) ^ level i := by
  rw [← Real.exp_natCast_mul, E]
  congr 1
  ring

theorem exp_one : Real.exp (-1 * Real.log 16) = 1 / 16 := by
  rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem w_eq (i : Fin 4) : w i = (1 / 16) ^ level i := by
  fin_cases i <;> norm_num [w, level, r]

theorem w_pos (i : Fin 4) : 0 < w i := by
  rw [w_eq]
  positivity

theorem exp_neg_E (i : Fin 4) : Real.exp (-1 * E i) = w i := by
  rw [exp_E, exp_one, w_eq]

/-- Boltzmann factors of energy differences are ratios of weights. -/
theorem exp_sub (i j : Fin 4) : Real.exp (-1 * (E j - E i)) = w j / w i := by
  rw [mul_sub, Real.exp_sub, exp_neg_E, exp_neg_E]

/-! ### Rates -/

/-- All rates between different levels are positive. -/
theorem rate_pos (i j : Fin 4) (h : i ≠ j) : 0 < rate i j := by
  have h1 := a01_gt
  have h2 := a02_gt
  have h3 := a03_gt
  have h4 := r_pos
  have h5 : 0 < a03 * r := mul_pos (by linarith) h4
  fin_cases i <;> fin_cases j <;> simp [rate] at h ⊢ <;> linarith

/-- Detailed balance in terms of the weights. -/
theorem rate_symm (i j : Fin 4) : rate i j * w j = rate j i * w i := by
  fin_cases i <;> fin_cases j <;> simp [rate, w] <;> ring

/-- The rates obey detailed balance at the inverse temperature `1`. -/
theorem detailedBalance : DetailedBalance E 1 rate := by
  intro i j
  rw [exp_sub, mul_div_assoc', rate_symm, mul_div_cancel_right₀ _ (w_pos i).ne']

/-- If both inequalities of Eq. (3) fail, the condition fails, whatever `k` is. -/
theorem not_condition {m z p : Fin 4}
    (h1 : rate m p * (1 + w p / w m / 2) - rate z p * (1 + w p / w z / 2) ≤
      rate m z * (1 - w z / w m))
    (h2 : rate m p * (w z / w m) ≤ rate z p) : ¬ TripletCondition E 1 rate m z p := by
  unfold TripletCondition
  simp only [exp_sub]
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact absurd h (not_lt.2 h1)
  · exact absurd h (not_lt.2 h2)

/-- Every triplet violates the three-level conditions. -/
theorem triplets (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    ¬ TripletCondition E 1 rate i j k := by
  have h1 := a01_gt
  have h2 := a02_gt
  have h3 := a03_gt
  have h4 := a02_lt
  have h5 := a03_lt
  have h6 := r_pos
  have h7 := r_lt
  have h8 : a03 * r < 2 * r := mul_lt_mul_of_pos_right (by linarith) h6
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hjk <;>
    refine not_condition ?_ ?_ <;> simp [rate, w] <;> linarith

end O12.Witness
