module

public import O12.Modes
public import O12.Witness

/-!
# The spectrum of the witness and its mode expansions

The generator `M` of the witness has the left eigenvectors `1` (eigenvalue `0`, conservation of
probability) and `f = g - μ` (eigenvalue `-1`), with `g = (0, 1, 2/3, 8/15)`. On the plane
`1 · v = f · v = 0` every real eigenvalue is below `-2` (`kernel`). Since `M` has an eigenbasis by
detailed balance, its ordered eigenvalues are `0, -1` and two numbers below `-2`, so a mode
expansion exists (`nonempty_modeExpansion`). In every mode expansion the slowest mode is the one
with eigenvalue `-1`, and `b₂(β)` is a fixed nonzero multiple of `f · Π(β)` (`b_eq`).
-/

open Matrix Finset

@[expose] public noncomputable section

namespace O12.Witness

/-- The generator of the witness. -/
abbrev M : Matrix (Fin 4) (Fin 4) ℝ := generator rate

/-- The linear functional `v ↦ c · v`. -/
def pairing (c : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i

theorem pairing_apply (c v : Fin 4 → ℝ) : pairing c v = c ⬝ᵥ v := by
  simp [pairing, dotProduct]

/-- The left eigenvector of the slow mode, `f = g - μ` with `g = (0, 1, 2/3, 8/15)`. -/
def f : Fin 4 → ℝ := fun i => g i - μ

/-- The total weight of a vector. -/
def total : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := pairing 1

/-- The overlap of a vector with the left eigenvector `f` of the slow mode. -/
def slow : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := pairing f

theorem total_apply (v : Fin 4 → ℝ) : total v = v 0 + v 1 + v 2 + v 3 := by
  simp [total, pairing_apply, dotProduct, Fin.sum_univ_four]

theorem slow_apply (v : Fin 4 → ℝ) :
    slow v = -μ * v 0 + (1 - μ) * v 1 + (2 / 3 - μ) * v 2 + (8 / 15 - μ) * v 3 := by
  simp [slow, pairing_apply, dotProduct, Fin.sum_univ_four, f, g]

/-! ### Left eigenvectors -/

/-- The entries of the generator. -/
theorem M_eq : M = !![
    -(a01 / 16 + a02 / 256 + a03 * r), a01, a02, a03;
    a01 / 16, -(a01 + 1 / 16 + 48 / 5 * r), 1, 3 / 5;
    a02 / 256, 1 / 16, -(a02 + 1 + 128 / 5 * r), 1 / 10;
    a03 * r, 48 / 5 * r, 128 / 5 * r, -(a03 + 3 / 5 + 1 / 10)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, rate, sum_erase_eq_sub, Fin.sum_univ_four]

/-- Probability is conserved. -/
theorem total_mulVec (v : Fin 4 → ℝ) : total (M *ᵥ v) = 0 := by
  have h : (1 : Fin 4 → ℝ) ᵥ* M = 0 := by
    ext j
    simpa [vecMul, dotProduct] using sum_generator rate j
  rw [total, pairing_apply, dotProduct_mulVec, h, zero_dotProduct]

/-- `f` is a left eigenvector with eigenvalue `-1`. -/
theorem f_vecMul : f ᵥ* M = -f := by
  rw [M_eq]
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, f, g, a01, a02, a03]
  · linear_combination (-1) * μ_eq
  · ring
  · ring
  · ring

theorem slow_mulVec (v : Fin 4 → ℝ) : slow (M *ᵥ v) = -slow v := by
  rw [slow, pairing_apply, pairing_apply, dotProduct_mulVec, f_vecMul, neg_dotProduct]

/-- An eigenvector with eigenvalue `l ≠ 0` has total weight zero. -/
theorem total_eigen {v : Fin 4 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) : l * total v = 0 := by
  rw [← smul_eq_mul, ← map_smul, ← hv, total_mulVec]

/-- An eigenvector with eigenvalue `l ≠ -1` has no overlap with `f`. -/
theorem slow_eigen {v : Fin 4 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) : (l + 1) * slow v = 0 := by
  have h := slow_mulVec v
  rw [hv, map_smul, smul_eq_mul] at h
  linarith

/-! ### The other eigenvalues -/

theorem mulVec_two (v : Fin 4 → ℝ) : (M *ᵥ v) 2 =
    a02 / 256 * v 0 + 1 / 16 * v 1 - (a02 + 1 + 128 / 5 * r) * v 2 + 1 / 10 * v 3 := by
  rw [M_eq]
  simp only [mulVec, dotProduct, Fin.sum_univ_four, of_apply, Matrix.cons_val]
  ring

theorem mulVec_three (v : Fin 4 → ℝ) : (M *ᵥ v) 3 =
    a03 * r * v 0 + 48 / 5 * r * v 1 + 128 / 5 * r * v 2 - (a03 + 3 / 5 + 1 / 10) * v 3 := by
  rw [M_eq]
  simp only [mulVec, dotProduct, Fin.sum_univ_four, of_apply, Matrix.cons_val]
  ring

/-- On the plane `1 · v = f · v = 0` all real eigenvalues are below `-2`. -/
theorem kernel {v : Fin 4 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) (h0 : total v = 0)
    (h1 : slow v = 0) (hl : -2 ≤ l) : v = 0 := by
  have e2 := congrFun hv 2
  have e3 := congrFun hv 3
  rw [mulVec_two, Pi.smul_apply, smul_eq_mul] at e2
  rw [mulVec_three, Pi.smul_apply, smul_eq_mul] at e3
  rw [total_apply] at h0
  rw [slow_apply] at h1
  have hv1 : v 1 = -(2 / 3) * v 2 - 8 / 15 * v 3 := by linear_combination h1 + μ * h0
  have hv0 : v 0 = -(1 / 3) * v 2 - 7 / 15 * v 3 := by linear_combination h0 - h1 - μ * h0
  rw [hv0, hv1] at e2 e3
  have b2 := a02_gt
  have b3 := a03_gt
  have b4 := a02_lt
  have b5 := a03_lt
  have b6 := r_pos
  have b7 := r_lt
  have b8 : 0 < a03 * r := mul_pos (by linarith) b6
  have b9 : a03 * r < 2 * r := mul_lt_mul_of_pos_right (by linarith) b6
  obtain ⟨A, hA⟩ : ∃ A, A = a02 / 768 + 1 / 24 + a02 + 1 + 128 / 5 * r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = a03 + 7 / 10 + 7 / 15 * (a03 * r) + 128 / 25 * r := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / 15 - 7 / 3840 * a02 + 96 / 5 * r - a03 * r / 3 := ⟨_, rfl⟩
  have q : (l + A) * v 2 ^ 2 + (l + B) * v 3 ^ 2 = C * (v 2 * v 3) := by
    rw [hA, hB, hC]
    linear_combination (-v 2) * e2 - v 3 * e3
  have hA' : 2 / 5 ≤ l + A := by linarith
  have hB' : 1 / 10 ≤ l + B := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hC1 : C ≤ 1 / 10 := by linarith
  have q1 := mul_le_mul_of_nonneg_right hA' (sq_nonneg (v 2))
  have q2 := mul_le_mul_of_nonneg_right hB' (sq_nonneg (v 3))
  have q3 : C * (v 2 * v 3) ≤ C * ((v 2 ^ 2 + v 3 ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v 2 - v 3)]) hC0
  have q4 : C * ((v 2 ^ 2 + v 3 ^ 2) / 2) ≤ 1 / 10 * ((v 2 ^ 2 + v 3 ^ 2) / 2) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have s2 := sq_nonneg (v 2)
  have s3 := sq_nonneg (v 3)
  have z2 : v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have z3 : v 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have z0 : v 0 = 0 := by rw [hv0, z2, z3]; ring
  have z1 : v 1 = 0 := by rw [hv1, z2, z3]; ring
  ext i
  fin_cases i <;> assumption

/-! ### Eigenbases -/

variable {V : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)}

/-- A nonzero functional does not vanish on a whole basis. -/
theorem exists_ne_zero (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) : ∃ k, φ (V k) ≠ 0 := by
  by_contra h
  push Not at h
  exact hφ (V.ext fun k => by simp [h k])

theorem total_ne : total ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h ![1, 0, 0, 0]
  simp [total_apply] at h1

theorem slow_ne : slow ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h ![0, 1, 0, 0]
  simp [slow_apply] at h1
  linarith [μ_lt]

/-- An eigenvalue is simple if some functional is injective on its eigenspace. -/
theorem eq_of_eigen (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) {l : ℝ} {j k : Fin 4}
    (hj : M *ᵥ V j = l • V j) (hk : M *ᵥ V k = l • V k)
    (h : ∀ u, M *ᵥ u = l • u → φ u = 0 → u = 0) : j = k := by
  by_contra hne
  have hu : M *ᵥ (φ (V k) • V j - φ (V j) • V k) = l • (φ (V k) • V j - φ (V j) • V k) := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hj, hk, smul_sub, smul_comm l, smul_comm l]
  have h0 := h _ hu (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
  have h1 : φ (V j) = 0 := by
    have h2 := congrArg (fun v => V.repr v k) h0
    simpa [Finsupp.single_apply, hne] using h2
  exact V.ne_zero j (h _ hj h1)

theorem zero_simple {u : Fin 4 → ℝ} (hu : M *ᵥ u = (0 : ℝ) • u) (h : total u = 0) : u = 0 :=
  kernel hu h (by simpa using slow_eigen hu) (by norm_num)

theorem one_simple {u : Fin 4 → ℝ} (hu : M *ᵥ u = (-1 : ℝ) • u) (h : slow u = 0) : u = 0 :=
  kernel hu (by simpa using total_eigen hu) h (by norm_num)

/-- Every eigenvalue is `0`, `-1` or less than `-2`. -/
theorem eigen_cases {v : Fin 4 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) (h : v ≠ 0) :
    l = 0 ∨ l = -1 ∨ l < -2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have h3 : total v = 0 := (mul_eq_zero.1 (total_eigen hv)).resolve_left h0
  have h4 : slow v = 0 := (mul_eq_zero.1 (slow_eigen hv)).resolve_left fun h5 => h1 (by linarith)
  exact h (kernel hv h3 h4 h2)

/-! ### Mode expansions -/

theorem partition_pos (β : ℝ) : 0 < ∑ j, Real.exp (-β * E j) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Thermal states are normalized. -/
theorem total_thermal (β : ℝ) : total (thermal E β) = 1 := by
  have h := (partition_pos β).ne'
  rw [total, pairing_apply, dotProduct]
  simp only [thermal, Pi.one_apply, one_mul]
  rw [← sum_div, div_self h]

/-- The slow overlap vanishes at the bath temperature. -/
theorem slow_thermal_one : slow (thermal E 1) = 0 := by
  have h : -μ * w 0 + (1 - μ) * w 1 + (2 / 3 - μ) * w 2 + (8 / 15 - μ) * w 3 = 0 := by
    simp only [w, Matrix.cons_val]
    linear_combination (-1) * μ_eq
  have h2 : slow (thermal E 1) = (-μ * w 0 + (1 - μ) * w 1 + (2 / 3 - μ) * w 2 +
      (8 / 15 - μ) * w 3) / ∑ j, w j := by
    simp only [slow_apply, thermal, exp_neg_E]
    ring
  rw [h2, h, zero_div]

/-- The witness has a mode expansion. -/
theorem nonempty_modeExpansion : Nonempty (ModeExpansion (by norm_num) E 1 rate) := by
  obtain ⟨eig, V, hanti, hV⟩ := exists_eigenbasis M w w_pos (by
    intro i j
    by_cases h : i = j
    · rw [h]
    · simpa [M, generator, h, Ne.symm h] using rate_symm i j)
  have hc : ∀ k, eig k = 0 ∨ eig k = -1 ∨ eig k < -2 := fun k => eigen_cases (hV k) (V.ne_zero k)
  have u0 : ∀ j k, eig j = 0 → eig k = 0 → j = k := fun j k hj hk =>
    eq_of_eigen total (hj ▸ hV j) (hk ▸ hV k) fun u => zero_simple
  have u1 : ∀ j k, eig j = -1 → eig k = -1 → j = k := fun j k hj hk =>
    eq_of_eigen slow (hj ▸ hV j) (hk ▸ hV k) fun u => one_simple
  obtain ⟨p, hp⟩ := exists_ne_zero (V := V) total total_ne
  obtain ⟨q, hq⟩ := exists_ne_zero (V := V) slow slow_ne
  have ep : eig p = 0 := (mul_eq_zero.1 (total_eigen (hV p))).resolve_right hp
  have eq' : eig q = -1 := by linarith [(mul_eq_zero.1 (slow_eigen (hV q))).resolve_right hq]
  have e0 : eig 0 = 0 := by
    have h := hanti (Fin.zero_le p)
    rcases hc 0 with h0 | h0 | h0 <;> linarith
  have p0 : p = 0 := u0 p 0 ep e0
  have q0 : 1 ≤ q := by
    refine Fin.one_le_of_ne_zero fun h => ?_
    rw [h, e0] at eq'
    norm_num at eq'
  have e1 : eig 1 = -1 := by
    have h := hanti q0
    rcases hc 1 with h0 | h0 | h0
    · exact absurd (u0 1 0 h0 e0) (by decide)
    · exact h0
    · linarith
  have e2 : eig 2 < -1 := by
    have h := hanti (show (1 : Fin 4) ≤ 2 by decide)
    rcases hc 2 with h0 | h0 | h0
    · linarith
    · exact absurd (u1 2 1 h0 e1) (by decide)
    · linarith
  refine ⟨⟨eig, V, fun k β => V.repr (thermal E β - thermal E 1) k, hV, hanti, e0, ?_, ?_, ?_⟩⟩
  · exact lt_of_eq_of_lt e1 (by norm_num)
  · exact lt_of_lt_of_eq e2 e1.symm
  · intro β
    have hs := V.sum_repr (thermal E β - thermal E 1)
    have hz : V.repr (thermal E β - thermal E 1) 0 = 0 := by
      have h := congrArg total hs
      rw [map_sub total, total_thermal, total_thermal, sub_self, map_sum,
        sum_eq_single_of_mem 0 (mem_univ _), map_smul, smul_eq_mul] at h
      · exact (mul_eq_zero.1 h).resolve_right (p0 ▸ hp)
      · intro k _ hk
        rw [map_smul, smul_eq_mul, (mul_eq_zero.1 (total_eigen (hV k))).resolve_left
          fun h0 => hk (u0 k 0 h0 e0), mul_zero]
    rw [← add_sum_erase univ _ (mem_univ 0), hz, zero_smul, zero_add] at hs
    exact (add_eq_of_eq_sub' hs).symm

/-- In every mode expansion, `b₂(β)` is a fixed nonzero multiple of `f · Π(β)`. -/
theorem b_eq (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ c, c ≠ 0 ∧ ∀ β, S.b 1 β = c * slow (thermal E β) := by
  obtain ⟨q, hq⟩ := exists_ne_zero (V := S.V) slow slow_ne
  have eq' : S.eig q = -1 := by
    linarith [(mul_eq_zero.1 (slow_eigen (S.eigenvector q))).resolve_right hq]
  have e0 : S.eig 0 = 0 := S.first
  have e1 : S.eig 1 < 0 := S.second
  have e2 : S.eig 2 < S.eig 1 := S.third
  have q0 : 1 ≤ q := by
    refine Fin.one_le_of_ne_zero fun h => ?_
    rw [h, e0] at eq'
    norm_num at eq'
  have e1' : S.eig 1 = -1 := by
    have h := S.antitone q0
    rcases eigen_cases (S.eigenvector 1) (S.V.ne_zero 1) with h0 | h0 | h0 <;> linarith
  have hk : ∀ k, k ≠ 0 → k ≠ 1 → slow (S.V k) = 0 := by
    intro k h0 h1
    have h2 : 2 ≤ k := by omega
    have h3 := S.antitone h2
    exact (mul_eq_zero.1 (slow_eigen (S.eigenvector k))).resolve_left fun h4 => by linarith
  have h1 : slow (S.V 1) ≠ 0 := by
    by_cases h : q = 1
    · exact h ▸ hq
    · exact absurd (hk q (by rintro rfl; exact absurd q0 (by decide)) h) hq
  refine ⟨(slow (S.V 1))⁻¹, inv_ne_zero h1, fun β => ?_⟩
  have h := congrArg slow (S.expansion β)
  rw [map_add, slow_thermal_one, zero_add, map_sum, sum_eq_single_of_mem 1 (by simp), map_smul,
    smul_eq_mul] at h
  · rw [h]
    field_simp
  · intro k hk0 hk1
    rw [map_smul, hk k (mem_erase.1 hk0).1 hk1, smul_zero]

end O12.Witness
