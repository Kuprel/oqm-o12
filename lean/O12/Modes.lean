module

public import O12.Defs

/-!
# Generators and ordered eigenbases

Two general facts used for the counterexample.

* The columns of a generator sum to zero, so it preserves the total probability.
* If `M i j * w j` is symmetric in `i, j` for positive weights `w` (detailed balance), scaling by
  `√w` turns `M` into a symmetric matrix. So the spectral theorem gives a real eigenbasis of `M`,
  and a sorting permutation lists it with decreasing eigenvalues.
-/

open Matrix Finset

@[expose] public noncomputable section

namespace O12

variable {n : ℕ}

/-- The columns of a generator sum to zero. -/
theorem sum_generator (a : Fin n → Fin n → ℝ) (j : Fin n) : ∑ i, generator a i j = 0 := by
  rw [← add_sum_erase univ _ (mem_univ j)]
  have h : ∑ i ∈ univ.erase j, generator a i j = ∑ i ∈ univ.erase j, a i j :=
    sum_congr rfl fun i hi => by simp [generator, (mem_erase.1 hi).1]
  rw [h]
  simp [generator]

/-- The scaling `v ↦ (√(w i) * v i)`, as a linear equivalence. -/
def scaling (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℝ ℝ (√(w i)) (Real.sqrt_pos.2 (hw i)).ne'

theorem scaling_apply (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (v : Fin n → ℝ) (i : Fin n) :
    scaling w hw v i = √(w i) * v i := by
  simp [scaling]

/-- A real matrix with detailed balance has an eigenbasis with decreasing eigenvalues. -/
theorem exists_eigenbasis (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hM : ∀ i j, M i j * w j = M j i * w i) :
    ∃ (eig : Fin n → ℝ) (V : Module.Basis (Fin n) ℝ (Fin n → ℝ)),
      Antitone eig ∧ ∀ k, M *ᵥ V k = eig k • V k := by
  have hs : ∀ i, 0 < √(w i) := fun i => Real.sqrt_pos.2 (hw i)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i j * √(w j) / √(w i)
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, conjTranspose_apply, of_apply, star_trivial]
    rw [div_eq_div_iff (hs j).ne' (hs i).ne', mul_assoc, Real.mul_self_sqrt (hw i).le, mul_assoc,
      Real.mul_self_sqrt (hw j).le, hM i j]
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i => -hA.eigenvalues i
  let B : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    ((hA.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).map
      (scaling w hw)).reindex σ.symm
  have hB : ∀ k i, B k i = √(w i) * hA.eigenvectorBasis (σ k) i := by
    intro k i
    simp [B, scaling_apply]
  refine ⟨fun k => hA.eigenvalues (σ k), B, ?_, ?_⟩
  · intro i j hij
    have h := Tuple.monotone_sort (fun i => -hA.eigenvalues i) hij
    simpa using h
  · intro k
    ext i
    have h := congrFun (hA.mulVec_eigenvectorBasis (σ k)) i
    simp only [mulVec, dotProduct, A, of_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    simp only [hB]
    rw [mul_left_comm, ← h, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := (hs i).ne'
    field_simp

end O12
