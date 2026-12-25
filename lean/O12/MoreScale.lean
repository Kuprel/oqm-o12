module

public import O12.MoreWitness

/-!
# Scaling all rates by one constant

Multiplying every rate by one constant `c > 0` multiplies the generator by `c`
(`generator_smul`). It keeps detailed balance, the conditions of Eq. (3) (`tripletCondition_smul`:
`k` is unchanged, and each inequality is homogeneous of degree one), and the mode expansions, with
the same modes and the same `b_k` and the eigenvalues multiplied by `c` (`ModeExpansion.scale`).
So the witness with its rates scaled down has level gaps as large as wanted compared with its
rates (`counterexampleRateGap`).
-/

open Matrix Finset Filter Set O12.DefsMore O12.Witness

@[expose] public noncomputable section

namespace O12.More

variable {N : ℕ}

theorem generator_smul (c : ℝ) (a : Fin N → Fin N → ℝ) : generator (c • a) = c • generator a := by
  ext i j
  by_cases h : i = j
  · simp [generator, h, mul_sub, Finset.mul_sum]
  · simp [generator, h]

theorem detailedBalance_smul {E : Fin N → ℝ} {βb c : ℝ} {a : Fin N → Fin N → ℝ}
    (h : DetailedBalance E βb a) : DetailedBalance E βb (c • a) := fun i j => by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h i j, mul_assoc]

theorem mul_lt_mul_iff_left' {c x y : ℝ} (hc : 0 < c) : c * x < c * y ↔ x < y :=
  ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩

/-- Eq. (3) does not change when every rate is multiplied by one constant `c > 0`. -/
theorem tripletCondition_smul {E : Fin N → ℝ} {βb c : ℝ} {a : Fin N → Fin N → ℝ} (hc : 0 < c)
    (m z p : Fin N) : TripletCondition E βb (c • a) m z p ↔ TripletCondition E βb a m z p := by
  simp only [TripletCondition, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add,
    mul_div_mul_left _ _ hc.ne', gt_iff_lt, ← mul_sub, mul_lt_mul_iff_left' hc]

/-- A mode expansion for rates `a'` whose generator is `c > 0` times that of `a`: the same modes and
the same `b_k`, with the eigenvalues multiplied by `c`. -/
def scaleExpansion {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a a' : Fin N → Fin N → ℝ}
    (S : ModeExpansion hN E βb a) {c : ℝ} (hc : 0 < c) (h : generator a' = c • generator a) :
    ModeExpansion hN E βb a' where
  eig k := c * S.eig k
  V := S.V
  b := S.b
  eigenvector k := by rw [h, Matrix.smul_mulVec, S.eigenvector, smul_smul]
  antitone _ _ hij := mul_le_mul_of_nonneg_left (S.antitone hij) hc.le
  first := by
    show c * S.eig _ = 0
    rw [S.first, mul_zero]
  second := mul_neg_of_pos_of_neg hc S.second
  third := mul_lt_mul_of_pos_left S.third hc
  expansion := S.expansion

/-! ### The witness with its rates scaled down -/

/-- The sum of the absolute values of the witness's rates. -/
def rateSum : ℝ := ∑ k, ∑ l, |rate k l|

theorem abs_rate_le (k l : Fin 4) : |rate k l| ≤ rateSum :=
  (single_le_sum (f := fun l => |rate k l|) (fun _ _ => abs_nonneg _) (mem_univ l)).trans
    (single_le_sum (f := fun k => ∑ l, |rate k l|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k))

/-- **The rate-relative reading of "not nearly degenerate".** The witness with all rates
multiplied by `c = log 16 / (1 + |δ| ∑ |rate k l|)` has every level gap larger than `δ` times every
rate, and is still a counterexample in all the readings. -/
theorem counterexampleRateGap : CounterexampleRateGap := by
  intro δ
  have hT : 0 ≤ rateSum := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 1 + |δ| * rateSum := by positivity
  set c := Real.log 16 / (1 + |δ| * rateSum) with hc_def
  have hc : 0 < c := div_pos log_pos hden
  have hgen : generator (c • rate) = c • generator rate := generator_smul c rate
  have hgen' : generator rate = c⁻¹ • generator (c • rate) := by
    rw [hgen, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have key : ∀ S : ModeExpansion (by norm_num) E 1 (c • rate),
      ∃ β, 0 < β ∧ β < 1 ∧ S.b 1 β ≠ 0 ∧ HasDerivAt (S.b 1) 0 β ∧
        ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β :=
    fun S => max_stationary (scaleExpansion S (inv_pos.2 hc) hgen')
  obtain ⟨S0⟩ := nonempty_modeExpansion
  have S : ModeExpansion (by norm_num) E 1 (c • rate) := scaleExpansion S0 hc hgen
  have hdb : DetailedBalance E 1 (c • rate) := detailedBalance_smul detailedBalance
  have heff : MpembaEffect (by norm_num) E 1 (c • rate) := by
    obtain ⟨β, h0, h1, -, -, h⟩ := key S
    exact ⟨S, β, h0, h1.ne,
      Filter.mem_of_superset (Ioi_mem_nhds h0) fun β' hβ' => h β' (le_of_lt hβ')⟩
  refine ⟨E, 1, c • rate, strictMono_E, one_pos, fun i j h => mul_pos hc (rate_pos i j h), hdb,
    fun i j k hij hjk => (tripletCondition_smul hc i j k).not.2 (triplets i j k hij hjk), gap_one,
    ?_, ⟨S⟩, key,
    fun ν hν => (criterionIffNorm 4 (by norm_num) E 1 (c • rate) strictMono_E one_pos hdb ⟨S⟩ ν
      hν).1 heff,
    (criterionIffRelEntropy 4 (by norm_num) E 1 (c • rate) strictMono_E one_pos hdb ⟨S⟩).1 heff⟩
  intro i j k l hij
  have h1 : Real.log 16 ≤ E j - E i := gap i j hij
  show δ * (c * rate k l) < E j - E i
  have e1 : δ * (c * rate k l) ≤ |δ| * (c * |rate k l|) :=
    calc δ * (c * rate k l) ≤ |δ * (c * rate k l)| := le_abs_self _
      _ = |δ| * (c * |rate k l|) := by rw [abs_mul, abs_mul, abs_of_pos hc]
  have e2 : |δ| * (c * |rate k l|) ≤ |δ| * (c * rateSum) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_rate_le k l) hc.le) (abs_nonneg δ)
  have e3 : c * (1 + |δ| * rateSum) = Real.log 16 := div_mul_cancel₀ _ hden.ne'
  have e4 : |δ| * (c * rateSum) = c * (1 + |δ| * rateSum) - c := by ring
  linarith

end O12.More
