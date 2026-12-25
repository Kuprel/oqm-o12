module

public import O12.Main
public import O12.MoreDistance

/-!
# The witness under the further readings

For the four-level witness of `O12.Witness` (`βb = 1`):

* `max_stationary`: in every mode expansion, at one point `β` strictly between `0` and `1`, `|b₂|`
  attains its maximum over all `β' ≥ 0`, `b₂ ≠ 0` and `db₂/dβ = 0` (from `Witness.exists_max`).
  This gives the counterexample under the global-maximum reading and under the criterion of version
  2 of the paper, and, with `Witness.gap`, refutes version 2's conjecture with its non-degeneracy
  assumption.
* `counterexampleDist`: the two states `x = 16^{-β} = 1023/1024` and `127/128` are hotter than the
  bath; the hotter one starts farther from equilibrium in the `L¹` distance (`l1_thermal`: for
  `1/2 ≤ x ≤ 1` the `L¹` distance is `2 (Π₀(βb) - Π₀(β))`) and, by `order_of_admissible`, is
  closer to equilibrium at late times in every norm and in relative entropy, since its `|b₂|` is
  smaller.
-/

open Matrix Finset Filter Topology Set O12.DefsMore O12.Witness

@[expose] public noncomputable section

namespace O12.More

/-! ### Global maximum and stationary point -/

/-- In every mode expansion of the witness, `|b₂|` attains its maximum over `β ≥ 0` at a point
strictly between `0` and `βb = 1`, where `b₂ ≠ 0` and `db₂/dβ = 0`. -/
theorem max_stationary (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ β, 0 < β ∧ β < 1 ∧ S.b 1 β ≠ 0 ∧ HasDerivAt (S.b 1) 0 β ∧
      ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β := by
  obtain ⟨c, hc, h⟩ := b_eq S
  obtain ⟨β, h0, h1, h2, h3⟩ := exists_max
  have hd := (differentiable_slow β).hasDerivAt
  have hm : IsLocalMax (fun β' => slow (thermal E β')) β :=
    Filter.mem_of_superset (Ioi_mem_nhds h0) fun β' hβ' =>
      (le_abs_self _).trans (h3 β' (le_of_lt hβ'))
  rw [hm.deriv_eq_zero] at hd
  refine ⟨β, h0, h1, ?_, ?_, fun β' hβ' => ?_⟩
  · rw [h]
    exact mul_ne_zero hc h2.ne'
  · rw [show S.b 1 = fun β' => c * slow (thermal E β') from funext h]
    simpa using hd.const_mul c
  · show |S.b 1 β'| ≤ |S.b 1 β|
    rw [h, h, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((h3 β' hβ').trans (le_abs_self _)) (abs_nonneg _)

/-- Version 2's gap condition for the witness, with `δ = log 16`. -/
theorem gap_one (i j : Fin 4) (h : i < j) : Real.log 16 ≤ 1 * (E j - E i) := by
  rw [one_mul]
  exact gap i j h

theorem counterexampleGlobalMax : CounterexampleGlobalMax :=
  ⟨E, 1, rate, strictMono_E, one_pos, rate_pos, detailedBalance, triplets, gap_one,
    nonempty_modeExpansion, fun S => global_max S⟩

theorem counterexampleStationary : CounterexampleStationary :=
  ⟨E, 1, rate, strictMono_E, one_pos, rate_pos, detailedBalance, triplets, gap_one,
    nonempty_modeExpansion, fun S => max_stationary S⟩

theorem tripletConjectureGlobalMax_false : ¬ TripletConjectureGlobalMax := by
  intro hc
  obtain ⟨S⟩ := nonempty_modeExpansion
  obtain ⟨β, h0, h1, h⟩ := global_max S
  exact hc 4 (by norm_num) E 1 rate strictMono_E one_pos rate_pos detailedBalance triplets
    ⟨S, β, h0, h1.ne, h⟩

theorem tripletConjectureStationary_false : ¬ TripletConjectureStationary := by
  intro hc
  obtain ⟨S⟩ := nonempty_modeExpansion
  obtain ⟨β, h0, h1, hb, hd, -⟩ := max_stationary S
  exact hc 4 (by norm_num) E 1 rate strictMono_E one_pos rate_pos detailedBalance triplets
    ⟨S, β, h0, h1.ne, hb, hd⟩

/-- Version 2's conjecture, with every gap at least `δ ≤ log 16` in units of `1/βb`, is false. -/
theorem tripletConjectureV2False : TripletConjectureV2False := by
  intro δ hδ hc
  obtain ⟨S⟩ := nonempty_modeExpansion
  obtain ⟨β, h0, h1, hb, hd, -⟩ := max_stationary S
  exact hc 4 (by norm_num) E 1 rate strictMono_E one_pos
    (fun i j h => hδ.trans (gap_one i j h)) rate_pos detailedBalance triplets
    ⟨S, β, h0, h1.ne, hb, hd⟩

/-- Version 2's conjecture is false under the global-maximum reading. -/
theorem tripletConjectureV2GlobalMaxFalse : TripletConjectureV2GlobalMaxFalse := by
  intro δ hδ hc
  obtain ⟨S⟩ := nonempty_modeExpansion
  obtain ⟨β, h0, h1, h⟩ := global_max S
  exact hc 4 (by norm_num) E 1 rate strictMono_E one_pos
    (fun i j h => hδ.trans (gap_one i j h)) rate_pos detailedBalance triplets ⟨S, β, h0, h1.ne, h⟩

/-! ### The `L¹` norm -/

/-- The `L¹` norm on `ℝ^N` as a seminorm. -/
def l1Seminorm (N : ℕ) : Seminorm ℝ (Fin N → ℝ) :=
  Seminorm.of (fun x => ∑ i, |x i|)
    (fun x y => by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_le_sum fun i _ => abs_add_le _ _)
    (fun c x => by simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, Real.norm_eq_abs])

theorem isNorm_l1 (N : ℕ) : IsNorm (l1Seminorm N) := fun x hx => by
  have hx' : ∑ i, |x i| = 0 := hx
  exact funext fun i =>
    abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).1 hx' i (mem_univ i))

/-! ### The two initial states -/

/-- The thermal state at the bath temperature. -/
theorem thermal_one (i : Fin 4) : thermal E 1 i = w i / (273 / 256 + r) := by
  have h : ∑ j, w j = 273 / 256 + r := by
    simp only [Fin.sum_univ_four, w, Matrix.cons_val]
    ring
  simp only [thermal, exp_neg_E, h]

/-- The thermal state with `x = 16^{-β}`. -/
theorem thermal_beta {x : ℝ} (hx : 0 < x) (i : Fin 4) :
    thermal E (beta x) i = x ^ level i / (1 + x + x ^ 2 + x ^ 64) := by
  simp only [thermal, exp_E, exp_beta hx, Fin.sum_univ_four, level, Matrix.cons_val, pow_zero,
    pow_one]

/-- For `1/2 ≤ x ≤ 1` only the ground level is less populated than at the bath temperature, so the
`L¹` distance is twice the deficit of the ground level. -/
theorem l1_thermal {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    l1Dist E 1 (thermal E (beta x)) = 2 * (1 / (273 / 256 + r) - 1 / (1 + x + x ^ 2 + x ^ 64)) := by
  have hx0 : 0 < x := by linarith
  have hr := r_pos
  have hr' : r ≤ (1 / 2) ^ 64 / 4 := by unfold r; norm_num
  have h64 : (1 / 2 : ℝ) ^ 64 ≤ x ^ 64 := pow_le_pow_left₀ (by norm_num) hx 64
  have h64' : x ^ 64 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hsq : 1 / 4 ≤ x ^ 2 := by nlinarith
  have hsq' : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  set D := 1 + x + x ^ 2 + x ^ 64 with hD
  have hD1 : 3 / 2 ≤ D := by rw [hD]; nlinarith [pow_nonneg hx0.le 64]
  have hD2 : D ≤ 4 := by rw [hD]; linarith
  have hDpos : 0 < D := by linarith
  set Z := 273 / 256 + r with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith
  have hZ2 : Z < 3 / 2 := by rw [hZ]; linarith [r_lt]
  have hZpos : 0 < Z := by linarith
  have e0 : thermal E (beta x) 0 - thermal E 1 0 ≤ 0 := by
    rw [thermal_beta hx0, thermal_one, sub_nonpos, div_le_div_iff₀ hDpos hZpos]
    simp only [level, w, Matrix.cons_val]
    norm_num
    linarith
  have e1 : 0 ≤ thermal E (beta x) 1 - thermal E 1 1 := by
    rw [thermal_beta hx0, thermal_one, sub_nonneg, div_le_div_iff₀ hZpos hDpos]
    simp only [level, w, Matrix.cons_val]
    norm_num
    nlinarith
  have e2 : 0 ≤ thermal E (beta x) 2 - thermal E 1 2 := by
    rw [thermal_beta hx0, thermal_one, sub_nonneg, div_le_div_iff₀ hZpos hDpos]
    simp only [level, w, Matrix.cons_val]
    nlinarith
  have e3 : 0 ≤ thermal E (beta x) 3 - thermal E 1 3 := by
    rw [thermal_beta hx0, thermal_one, sub_nonneg, div_le_div_iff₀ hZpos hDpos]
    simp only [level, w, Matrix.cons_val]
    nlinarith
  simp only [l1Dist, Fin.sum_univ_four]
  rw [abs_of_nonpos e0, abs_of_nonneg e1, abs_of_nonneg e2, abs_of_nonneg e3]
  simp only [thermal_beta hx0, thermal_one, level, w, Matrix.cons_val, ← hD, ← hZ]
  field_simp
  ring

/-- The hotter state has the smaller slow overlap. -/
theorem slow_lt :
    |slow (thermal E (beta (1023 / 1024)))| < |slow (thermal E (beta (127 / 128)))| := by
  have h1 := G_hot
  have h2 := G_warm
  have h3 := μ_lt
  rw [slow_beta (by norm_num), slow_beta (by norm_num), abs_of_pos (by linarith),
    abs_of_pos (by linarith)]
  linarith

theorem slowOverlap_lt (S : ModeExpansion (by norm_num) E 1 rate) :
    S.slowOverlap (beta (1023 / 1024)) < S.slowOverlap (beta (127 / 128)) := by
  obtain ⟨c, hc, h⟩ := slowOverlap_eq S
  rw [h, h]
  exact mul_lt_mul_of_pos_left slow_lt hc

/-- **The witness, in terms of the time evolution.** -/
theorem counterexampleDist : CounterexampleDist := by
  obtain ⟨S⟩ := nonempty_modeExpansion
  have hlt := slowOverlap_lt S
  refine ⟨E, 1, rate, strictMono_E, one_pos, rate_pos, detailedBalance, triplets, gap_one, ⟨S⟩,
    beta (1023 / 1024), beta (127 / 128), beta_pos (by norm_num) (by norm_num),
    beta_lt (by norm_num) (by norm_num), beta_lt_one (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [l1_thermal (by norm_num) (by norm_num), l1_thermal (by norm_num) (by norm_num)]
    have h : (1 : ℝ) + 127 / 128 + (127 / 128) ^ 2 + (127 / 128) ^ 64 <
        1 + 1023 / 1024 + (1023 / 1024) ^ 2 + (1023 / 1024) ^ 64 := by norm_num
    have h1 : (0 : ℝ) < 1 + 127 / 128 + (127 / 128) ^ 2 + (127 / 128) ^ 64 := by positivity
    have h2 := one_div_lt_one_div_of_lt h1 h
    linarith
  · exact (order_of_admissible (admissible_norm detailedBalance S (l1Seminorm 4)
      (isNorm_l1 4))).1 hlt
  · exact fun ν hν => (order_of_admissible (admissible_norm detailedBalance S ν hν)).1 hlt
  · exact (order_of_admissible (admissible_relEntropy detailedBalance S)).1 hlt

theorem tripletConjectureNorm_false : ¬ TripletConjectureNorm := by
  intro hc
  obtain ⟨E', βb, a, hE, hb, ha, hdb, ht, -, -, βh, βc, h0, h1, h2, -, -, hν, -⟩ :=
    counterexampleDist
  obtain ⟨ν, hνn, hno⟩ := hc 4 E' βb a (by norm_num) hE hb ha hdb ht
  exact hno ⟨βh, βc, h0, h0.trans h1, Or.inl ⟨h1, h2⟩, hν ν hνn⟩

theorem tripletConjectureRelEntropy_false : ¬ TripletConjectureRelEntropy := by
  intro hc
  obtain ⟨E', βb, a, hE, hb, ha, hdb, ht, -, -, βh, βc, h0, h1, h2, -, -, -, hk⟩ :=
    counterexampleDist
  exact hc 4 E' βb a (by norm_num) hE hb ha hdb ht ⟨βh, βc, h0, h0.trans h1, Or.inl ⟨h1, h2⟩, hk⟩

/-- Version 2's conjecture is false with the effect defined through norms. -/
theorem tripletConjectureV2NormFalse : TripletConjectureV2NormFalse := by
  intro δ hδ hc
  obtain ⟨E', βb, a, hE, hb, ha, hdb, ht, hg, -, βh, βc, h0, h1, h2, -, -, hν, -⟩ :=
    counterexampleDist
  obtain ⟨ν, hνn, hno⟩ :=
    hc 4 E' βb a (by norm_num) hE hb (fun i j h => hδ.trans (hg i j h)) ha hdb ht
  exact hno ⟨βh, βc, h0, h0.trans h1, Or.inl ⟨h1, h2⟩, hν ν hνn⟩

/-- Version 2's conjecture is false with the effect defined through the relative entropy. -/
theorem tripletConjectureV2RelEntropyFalse : TripletConjectureV2RelEntropyFalse := by
  intro δ hδ hc
  obtain ⟨E', βb, a, hE, hb, ha, hdb, ht, hg, -, βh, βc, h0, h1, h2, -, -, -, hk⟩ :=
    counterexampleDist
  exact hc 4 E' βb a (by norm_num) hE hb (fun i j h => hδ.trans (hg i j h)) ha hdb ht
    ⟨βh, βc, h0, h0.trans h1, Or.inl ⟨h1, h2⟩, hk⟩

end O12.More
