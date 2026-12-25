module

public import O12.DefsMore

/-!
# The master equation, its solution `exp (t M) p₀` and its mode expansion

* `hasDerivAt_flow`: `t ↦ exp (t M) p₀` has derivative `M exp (t M) p₀` (Mathlib's derivative of
  the exponential; inside this one proof the `L^∞` operator norm on matrices is opened as a scoped
  instance, which induces the usual topology, so `flow` itself does not depend on it).
* `flow_unique`, `flow_eq_of_hasDerivAt`: solutions of `ṗ = M p` are unique (Gronwall's
  inequality, `ODE_solution_unique`), since `p ↦ M p` is Lipschitz.
* `generator_mulVec_thermal`: detailed balance makes `Π(βb)` stationary.
* `flow_expansion`: in a mode expansion, `Π(βb) + ∑ b_k e^{λ_k t} V_k` solves the master equation
  with the initial value `Π(β)`, so it is the time evolution.
* `slow_limit`: since `λ_k < λ₂` for `k ≥ 3`, `e^{-λ₂ t} (p(t) - Π(βb)) → b₂ V₂`.
-/

open Matrix Finset Filter Topology Set O12.DefsMore

@[expose] public noncomputable section

namespace O12.More

variable {N : ℕ}

/-! ### The solution of the master equation -/

theorem flow_zero (a : Fin N → Fin N → ℝ) (p₀ : Fin N → ℝ) : flow a 0 p₀ = p₀ := by
  simp [flow]

open scoped Matrix.Norms.Operator in
/-- The time derivative of `exp (t M) p₀` is `M exp (t M) p₀`. -/
theorem hasDerivAt_flow (a : Fin N → Fin N → ℝ) (p₀ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun u => flow a u p₀) (generator a *ᵥ flow a t p₀) t := by
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun A => A *ᵥ p₀
      map_add' := fun A B => Matrix.add_mulVec A B p₀
      map_smul' := fun c A => Matrix.smul_mulVec c A p₀ }
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (generator a) t)
  refine h.congr_deriv ?_
  show (generator a * NormedSpace.exp (t • generator a)) *ᵥ p₀ = _
  rw [← Matrix.mulVec_mulVec]
  rfl

theorem isMasterSolution_flow (a : Fin N → Fin N → ℝ) (p₀ : Fin N → ℝ) :
    IsMasterSolution a (fun t => flow a t p₀) :=
  fun t _ => (hasDerivAt_flow a p₀ t).hasDerivWithinAt

/-- The right side `p ↦ M p` of the master equation is Lipschitz. -/
theorem lipschitz_mulVec (M : Matrix (Fin N) (Fin N) ℝ) :
    ∃ K, LipschitzWith K (fun x : Fin N → ℝ => M *ᵥ x) :=
  ⟨_, (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).lipschitzWith⟩

/-- Every solution of the master equation on `[0, ∞)` is `exp (t M) p(0)`. -/
theorem flow_unique (a : Fin N → Fin N → ℝ) (p : ℝ → Fin N → ℝ) (hp : IsMasterSolution a p)
    (t : ℝ) (ht : 0 ≤ t) : p t = flow a t (p 0) := by
  obtain ⟨K, hK⟩ := lipschitz_mulVec (generator a)
  refine ODE_solution_unique (v := fun _ x => generator a *ᵥ x) (fun _ => hK)
    (f := p) (g := fun s => flow a s (p 0)) (a := 0) (b := t) ?_ ?_ ?_ ?_ ?_ ⟨ht, le_rfl⟩
  · exact fun s hs => (hp s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  · exact fun s hs => (hp s hs.1).mono (Ici_subset_Ici.2 hs.1)
  · exact fun s _ => (hasDerivAt_flow a (p 0) s).continuousAt.continuousWithinAt
  · exact fun s _ => (hasDerivAt_flow a (p 0) s).hasDerivWithinAt
  · exact (flow_zero a (p 0)).symm

/-- A solution of the master equation for all real times is `exp (t M) p(0)`. -/
theorem flow_eq_of_hasDerivAt (a : Fin N → Fin N → ℝ) (q : ℝ → Fin N → ℝ)
    (hq : ∀ t, HasDerivAt q (generator a *ᵥ q t) t) (t : ℝ) : q t = flow a t (q 0) := by
  obtain ⟨K, hK⟩ := lipschitz_mulVec (generator a)
  have h := ODE_solution_unique_univ (v := fun _ x => generator a *ᵥ x) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (f := q) (g := fun s => flow a s (q 0)) (t₀ := 0)
    (fun s => ⟨hq s, mem_univ _⟩) (fun s => ⟨hasDerivAt_flow a (q 0) s, mem_univ _⟩)
    (flow_zero a (q 0)).symm
  exact congrFun h t

/-- `exp (t M) p₀` is the unique solution of the master equation with `p(0) = p₀`. -/
theorem masterEquation : MasterEquation := fun _ a p₀ =>
  ⟨isMasterSolution_flow a p₀, flow_zero a p₀, fun p hp h0 t ht => by
    rw [flow_unique a p hp t ht, h0]⟩

/-! ### Mode expansion of the time evolution -/

theorem partition_pos (E : Fin N → ℝ) (β : ℝ) (h : 0 < N) : 0 < ∑ j, Real.exp (-β * E j) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, h⟩, mem_univ _⟩

/-- Detailed balance makes the thermal state at the bath temperature stationary. -/
theorem generator_mulVec_thermal {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}
    (h : DetailedBalance E βb a) : generator a *ᵥ thermal E βb = 0 := by
  ext i
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rw [← add_sum_erase univ _ (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, generator a i j * thermal E βb j =
      ∑ j ∈ univ.erase i, a i j * thermal E βb j :=
    sum_congr rfl fun j hj => by simp [generator, Ne.symm (mem_erase.1 hj).1]
  have h2 : generator a i i = -∑ l ∈ univ.erase i, a l i := by simp [generator]
  rw [h1, h2, neg_mul, sum_mul, neg_add_eq_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [h i l]
  simp only [thermal]
  rw [mul_assoc, mul_div_assoc', ← Real.exp_add]
  congr 3
  ring

/-- **The mode expansion of the time evolution**, `p(t) = Π(βb) + ∑_{k ≥ 2} b_k e^{λ_k t} V_k`. -/
theorem flow_expansion {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}
    (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a) (β t : ℝ) :
    flow a t (thermal E β) = thermal E βb +
      ∑ k ∈ univ.erase ⟨0, by omega⟩, (S.b k β * Real.exp (S.eig k * t)) • S.V k := by
  set q : ℝ → Fin N → ℝ := fun t => thermal E βb +
    ∑ k ∈ univ.erase ⟨0, by omega⟩, (S.b k β * Real.exp (S.eig k * t)) • S.V k with hq
  have h0 : q 0 = thermal E β := by simp [q, S.expansion β]
  have hd : ∀ t, HasDerivAt q (generator a *ᵥ q t) t := by
    intro t
    have h : HasDerivAt q (∑ k ∈ univ.erase ⟨0, by omega⟩,
        (S.b k β * (Real.exp (S.eig k * t) * (S.eig k * 1))) • S.V k) t := by
      refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun k _ => ?_)
      exact ((((hasDerivAt_id t).const_mul (S.eig k)).exp).const_mul (S.b k β)).smul_const
        (S.V k)
    convert h using 1
    simp only [q, mulVec_add, generator_mulVec_thermal hdb, zero_add, mulVec_sum, mulVec_smul,
      S.eigenvector, smul_smul]
    refine sum_congr rfl fun k _ => ?_
    ring_nf
  have h := flow_eq_of_hasDerivAt a q hd t
  rw [h0] at h
  exact h.symm

theorem flowModeExpansion : FlowModeExpansion := fun _ _ _ _ _ hdb S β t =>
  flow_expansion hdb S β t

/-- The modes after the slowest one decay strictly faster. -/
theorem eig_lt {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}
    (S : ModeExpansion hN E βb a) {k : Fin N} (h0 : k ≠ ⟨0, by omega⟩) (h1 : k ≠ ⟨1, by omega⟩) :
    S.eig k < S.eig ⟨1, by omega⟩ := by
  have h2 : (⟨2, by omega⟩ : Fin N) ≤ k := by
    rw [Fin.le_def]
    have := Fin.val_ne_of_ne h0
    have := Fin.val_ne_of_ne h1
    simp only at *
    omega
  exact lt_of_le_of_lt (S.antitone h2) S.third

/-- **`b₂` is the coefficient of the slowest mode**: `e^{-λ₂ t} (p(t) - Π(βb)) → b₂ V₂`. -/
theorem slow_limit {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}
    (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a) (β : ℝ) :
    Tendsto (fun t => Real.exp (-S.eig ⟨1, by omega⟩ * t) •
        (flow a t (thermal E β) - thermal E βb))
      atTop (𝓝 (S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩)) := by
  have heq : (fun t => Real.exp (-S.eig ⟨1, by omega⟩ * t) •
      (flow a t (thermal E β) - thermal E βb)) = fun t => ∑ k ∈ univ.erase ⟨0, by omega⟩,
        (S.b k β * Real.exp ((S.eig k - S.eig ⟨1, by omega⟩) * t)) • S.V k := by
    funext t
    rw [flow_expansion hdb S β t, add_sub_cancel_left, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [heq]
  have hlim : ∀ k ∈ univ.erase (⟨0, by omega⟩ : Fin N),
      Tendsto (fun t => (S.b k β * Real.exp ((S.eig k - S.eig ⟨1, by omega⟩) * t)) • S.V k)
        atTop (𝓝 (if k = ⟨1, by omega⟩ then S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩ else 0)) := by
    intro k hk
    split_ifs with h1
    · subst h1
      simp
    · have hlt : S.eig k - S.eig ⟨1, by omega⟩ < 0 :=
        sub_neg.2 (eig_lt S (mem_erase.1 hk).1 h1)
      have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlt)
      simpa using (h.const_mul (S.b k β)).smul_const (S.V k)
  have h := tendsto_finsetSum _ hlim
  rwa [sum_ite_eq', ite_eq_left (mem_erase.2 ⟨by simp, mem_univ _⟩)] at h

theorem slowestMode : SlowestMode := fun _ _ _ _ _ hdb S β => slow_limit hdb S β

end O12.More
