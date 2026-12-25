module

public import O12.MoreFlow
public import O12.MorePlateau

/-!
# The `|b₂|` criterion is the effect defined through the distance of `p(t)` from equilibrium

By `slow_limit`, `e^{-λ₂ t} (p(t) - Π(βb)) → b₂ V₂`. Hence, for a norm `ν`,
`e^{-λ₂ t} ν(p(t) - Π(βb)) → |b₂| ν(V₂)` (`norm_limit`), and for the relative entropy
`e^{-2 λ₂ t} D(p(t) ‖ Π(βb)) → |b₂|² ∑ V₂ᵢ² / (2 Πᵢ)` (`relEntropy_limit`, from
`(1 + u) log (1 + u) - u = u²/2 + O(u³)`). In both cases the limit is a strictly increasing function
of `|b₂|`, so from some time on the state with the smaller `|b₂|` is the closer one
(`order_of_admissible`). With the results on local maxima of `MorePlateau` this gives the
equivalence of the registered `MpembaEffect` with `MpembaEffectDist` (`criterion_iff`).
-/

open Matrix Finset Filter Topology Set O12.DefsMore

@[expose] public noncomputable section

namespace O12.More

variable {N : ℕ} {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}

/-! ### Distances whose late-time behaviour is governed by `|b₂|` -/

/-- A distance `D` is governed by `|b₂|` in the mode expansion `S`: after multiplication by some
positive function of time, `D(p(t))` tends to a strictly increasing function of `|b₂(β)|`. -/
def Admissible (D : (Fin N → ℝ) → ℝ) (S : ModeExpansion hN E βb a) : Prop :=
  ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧ ∃ Φ : ℝ → ℝ, StrictMonoOn Φ (Ici 0) ∧
    ∀ β, Tendsto (fun t => c t * D (flow a t (thermal E β))) atTop (𝓝 (Φ (S.slowOverlap β)))

/-- For a governed distance, the order of `|b₂|` decides the order of the distances at late
times. -/
theorem order_of_admissible {D : (Fin N → ℝ) → ℝ} {S : ModeExpansion hN E βb a}
    (hD : Admissible D S) {β₁ β₂ : ℝ} :
    (S.slowOverlap β₁ < S.slowOverlap β₂ →
      ∀ᶠ t in atTop, D (flow a t (thermal E β₁)) < D (flow a t (thermal E β₂))) ∧
    ((∀ᶠ t in atTop, D (flow a t (thermal E β₁)) < D (flow a t (thermal E β₂))) →
      S.slowOverlap β₁ ≤ S.slowOverlap β₂) := by
  obtain ⟨c, hc, Φ, hΦ, hlim⟩ := hD
  have key : ∀ {x y : ℝ}, S.slowOverlap x < S.slowOverlap y →
      ∀ᶠ t in atTop, D (flow a t (thermal E x)) < D (flow a t (thermal E y)) := by
    intro x y hxy
    have h := (hlim x).eventually_lt (hlim y) (hΦ (abs_nonneg _) (abs_nonneg _) hxy)
    filter_upwards [h] with t ht
    exact lt_of_mul_lt_mul_left ht (hc t).le
  refine ⟨key, fun h => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨t, h1, h2⟩ := (h.and (key hlt)).exists
  exact lt_asymm h1 h2

/-- **The `|b₂|` criterion is the effect in terms of `p(t)`**, for every distance governed by
`|b₂|` in every mode expansion. -/
theorem criterion_iff (hE : StrictMono E) (hb : 0 < βb)
    (hS : Nonempty (ModeExpansion hN E βb a)) (D : (Fin N → ℝ) → ℝ)
    (hD : ∀ S : ModeExpansion hN E βb a, Admissible D S) :
    MpembaEffect hN E βb a ↔ MpembaEffectDist D E βb a := by
  constructor
  · rintro ⟨S, β, h0, hne, hmax⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨β₁, β₂, h1, h12, h2, hlt'⟩ :=
        (localMaxIffPair N hN E βb a hE S).1.1 ⟨β, h0, hlt, hmax⟩
      exact ⟨β₁, β₂, h1, h1.trans h12, Or.inl ⟨h12, h2⟩, (order_of_admissible (hD S)).1 hlt'⟩
    · obtain ⟨β₁, β₂, h2, h21, hlt'⟩ := (localMaxIffPair N hN E βb a hE S).2.1 ⟨β, hgt, hmax⟩
      exact ⟨β₁, β₂, hb.trans (h2.trans h21), hb.trans h2, Or.inr ⟨h2, h21⟩,
        (order_of_admissible (hD S)).1 hlt'⟩
  · rintro ⟨βf, βn, hf, -, hside, hev⟩
    obtain ⟨S⟩ := hS
    have hle := (order_of_admissible (hD S)).2 hev
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨β, h0, hlt, hmax⟩ := exists_localMax_hot hE S hf h1 h2 hle
      exact ⟨S, β, h0, hlt.ne, hmax⟩
    · obtain ⟨β, hgt, hmax⟩ := exists_localMax_cold hE S h1 h2 hle
      exact ⟨S, β, hb.trans hgt, hgt.ne', hmax⟩

/-! ### Norms -/

/-- The unit vectors of `ℝ^N`. -/
def unit (i : Fin N) : Fin N → ℝ := fun j => if i = j then 1 else 0

/-- A seminorm on `ℝ^N` is bounded by a multiple of the sup norm. -/
theorem seminorm_le (ν : Seminorm ℝ (Fin N → ℝ)) (x : Fin N → ℝ) :
    ν x ≤ (∑ i, ν (unit i)) * ‖x‖ := by
  calc ν x = ν (∑ i, x i • unit i) := congrArg ν (pi_eq_sum_univ x)
    _ ≤ ∑ i, ν (x i • unit i) :=
        le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
    _ = ∑ i, ‖x i‖ * ν (unit i) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ i, ‖x‖ * ν (unit i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg ν _)
    _ = (∑ i, ν (unit i)) * ‖x‖ := by rw [← mul_sum, mul_comm]

/-- Seminorms on `ℝ^N` are continuous. -/
theorem seminorm_continuous (ν : Seminorm ℝ (Fin N → ℝ)) : Continuous ν := by
  have hC : 0 ≤ ∑ i, ν (unit i) := sum_nonneg fun i _ => apply_nonneg ν _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hC⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub ν x y).trans (seminorm_le ν (x - y))

/-- For a norm, `e^{-λ₂ t} ν(p(t) - Π(βb)) → |b₂| ν(V₂)`. -/
theorem norm_limit (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a)
    (ν : Seminorm ℝ (Fin N → ℝ)) (β : ℝ) :
    Tendsto (fun t => Real.exp (-S.eig ⟨1, by omega⟩ * t) *
        normDist ν E βb (flow a t (thermal E β)))
      atTop (𝓝 (S.slowOverlap β * ν (S.V ⟨1, by omega⟩))) := by
  have h := ((seminorm_continuous ν).tendsto _).comp (slow_limit hdb S β)
  rw [map_smul_eq_mul, Real.norm_eq_abs] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, normDist, map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem admissible_norm (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a)
    (ν : Seminorm ℝ (Fin N → ℝ)) (hν : IsNorm ν) : Admissible (normDist ν E βb) S := by
  have hpos : 0 < ν (S.V ⟨1, by omega⟩) :=
    lt_of_le_of_ne (apply_nonneg ν _) fun h => S.V.ne_zero _ (hν _ h.symm)
  exact ⟨_, fun t => Real.exp_pos _, fun x => x * ν (S.V ⟨1, by omega⟩),
    fun x _ y _ hxy => mul_lt_mul_of_pos_right hxy hpos, norm_limit hdb S ν⟩

/-- **The criterion and the effect in every norm are the same.** -/
theorem criterionIffNorm : CriterionIffNorm := fun _ _ _ _ _ hE hb hdb hS ν hν =>
  criterion_iff hE hb hS _ fun S => admissible_norm hdb S ν hν

/-! ### Relative entropy -/

/-- `((1 + u) log (1 + u) - u) / u²`, extended by `1/2` at `0`. -/
def psi (u : ℝ) : ℝ := if u = 0 then 1 / 2 else ((1 + u) * Real.log (1 + u) - u) / u ^ 2

theorem psi_mul (u : ℝ) : (1 + u) * Real.log (1 + u) - u = psi u * u ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [psi, ite_eq_right hu, div_mul_cancel₀ _ (pow_ne_zero 2 hu)]

/-- `|psi u - 1/2| ≤ 4 |u|` for `|u| ≤ 1/2`, from the Taylor bound of `log`. -/
theorem psi_bound {u : ℝ} (hu : |u| ≤ 1 / 2) : |psi u - 1 / 2| ≤ 4 * |u| := by
  by_cases hu0 : u = 0
  · simp [psi, hu0]
  have hlt : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [sum_range_succ, range_one, sum_singleton, abs_neg, sub_neg_eq_add] at h
  set e := Real.log (1 + u) - u + u ^ 2 / 2 with he
  have he' : |e| ≤ 2 * |u| ^ 3 := by
    have h1 : |e| ≤ |u| ^ 3 / (1 - |u|) := by
      convert h using 2
      rw [he]
      ring
    have h2 : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (abs_nonneg u) 3]
    linarith
  have hsq : 0 < u ^ 2 := by positivity
  have heq : psi u - 1 / 2 = -u / 2 + (1 + u) * e / u ^ 2 := by
    rw [psi, ite_eq_right hu0, he]
    field_simp
    ring
  have h3 : |(1 + u) * e / u ^ 2| ≤ 3 * |u| := by
    rw [abs_div, abs_mul, abs_of_pos hsq, div_le_iff₀ hsq]
    have h4 : |1 + u| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [abs_le.1 hu]
    have h5 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    calc |1 + u| * |e| ≤ 3 / 2 * (2 * |u| ^ 3) :=
          mul_le_mul h4 he' (abs_nonneg _) (by norm_num)
      _ = 3 * |u| * u ^ 2 := by rw [h5]; ring
  rw [heq]
  calc |-u / 2 + (1 + u) * e / u ^ 2| ≤ |-u / 2| + |(1 + u) * e / u ^ 2| := abs_add_le _ _
    _ ≤ |u| / 2 + 3 * |u| := by
        rw [abs_div, abs_neg, abs_two]
        linarith
    _ ≤ 4 * |u| := by linarith [abs_nonneg u]

theorem tendsto_psi : Tendsto psi (𝓝 0) (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (g := fun u => 4 * |u|) ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact psi_bound hu.le
  · simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul 4)

theorem thermal_pos (hN : 3 ≤ N) (E : Fin N → ℝ) (β : ℝ) (i : Fin N) : 0 < thermal E β i :=
  div_pos (Real.exp_pos _) (lt_of_le_of_ne (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (partition_ne E hN β).symm)

theorem sum_thermal (hN : 3 ≤ N) (E : Fin N → ℝ) (β : ℝ) : ∑ i, thermal E β i = 1 := by
  simp only [thermal, ← sum_div]
  exact div_self (partition_ne E hN β)

/-- The time evolution conserves the total probability. -/
theorem sum_flow (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a) (β t : ℝ) :
    ∑ i, flow a t (thermal E β) i = 1 := by
  rw [flow_expansion hdb S β t]
  simp only [Pi.add_apply, sum_add_distrib, sum_thermal hN, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_zero fun k hk => by rw [total_V S (mem_erase.1 hk).1, mul_zero], add_zero]

/-- For the relative entropy, `e^{-2 λ₂ t} D(p(t) ‖ Π(βb)) → |b₂|² ∑ V₂ᵢ² / (2 Πᵢ)`. -/
theorem relEntropy_limit (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a) (β : ℝ) :
    Tendsto (fun t => Real.exp (-2 * S.eig ⟨1, by omega⟩ * t) *
        relEntropy E βb (flow a t (thermal E β)))
      atTop (𝓝 (S.slowOverlap β ^ 2 *
        ((∑ i, S.V ⟨1, by omega⟩ i ^ 2 / thermal E βb i) / 2))) := by
  set l := S.eig ⟨1, by omega⟩ with hl
  set π := thermal E βb with hπ
  set w : ℝ → Fin N → ℝ := fun t => Real.exp (-l * t) • (flow a t (thermal E β) - π) with hw
  set s : ℝ → ℝ := fun t => Real.exp (l * t) with hs
  have hπpos : ∀ i, 0 < π i := thermal_pos hN E βb
  have hwlim : Tendsto w atTop (𝓝 (S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩)) :=
    slow_limit hdb S β
  have hslim : Tendsto s atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg S.second)
  have hp : ∀ t i, flow a t (thermal E β) i = π i + s t * w t i := by
    intro t i
    simp only [hw, hs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add, show l * t + -l * t = 0 by ring, Real.exp_zero, one_mul]
    ring
  have hsumw : ∀ t, ∑ i, w t i = 0 := by
    intro t
    simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
      sum_flow hdb S β t, hπ, sum_thermal hN, sub_self, mul_zero]
  have heq : ∀ t, Real.exp (-2 * l * t) * relEntropy E βb (flow a t (thermal E β)) =
      ∑ i, π i * psi (s t * w t i / π i) * (w t i / π i) ^ 2 := by
    intro t
    have hst : Real.exp (-2 * l * t) * s t ^ 2 = 1 := by
      simp only [hs, ← Real.exp_natCast_mul, ← Real.exp_add]
      rw [show -2 * l * t + (2 : ℕ) * (l * t) = 0 by push_cast; ring, Real.exp_zero]
    have h1 : ∀ i, flow a t (thermal E β) i * Real.log (flow a t (thermal E β) i / π i) =
        π i * psi (s t * w t i / π i) * (s t * w t i / π i) ^ 2 + s t * w t i := by
      intro i
      have hpi := (hπpos i).ne'
      have h2 : flow a t (thermal E β) i / π i = 1 + s t * w t i / π i := by
        rw [hp, add_div, div_self hpi]
      have h3 := psi_mul (s t * w t i / π i)
      rw [h2, mul_assoc (π i), ← h3, hp]
      field_simp
      ring
    simp only [relEntropy, ← hπ, h1, sum_add_distrib]
    rw [← mul_sum, hsumw, mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (π i * psi (s t * w t i / π i) * (w t i / π i) ^ 2) * hst
  have hlim : Tendsto (fun t => ∑ i, π i * psi (s t * w t i / π i) * (w t i / π i) ^ 2) atTop
      (𝓝 (∑ i, π i * (1 / 2) * ((S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩) i / π i) ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hwi : Tendsto (fun t => w t i) atTop
        (𝓝 ((S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩) i)) :=
      ((continuous_apply i).tendsto _).comp hwlim
    have hu : Tendsto (fun t => s t * w t i / π i) atTop (𝓝 0) := by
      simpa using (hslim.mul hwi).div_const (π i)
    exact ((tendsto_psi.comp hu).const_mul (π i)).mul ((hwi.div_const (π i)).pow 2)
  rw [show (fun t => Real.exp (-2 * l * t) * relEntropy E βb (flow a t (thermal E β))) =
    fun t => ∑ i, π i * psi (s t * w t i / π i) * (w t i / π i) ^ 2 from funext heq]
  convert hlim using 2
  rw [slowOverlap_def, sq_abs, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hpi := (hπpos i).ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem admissible_relEntropy (hdb : DetailedBalance E βb a) (S : ModeExpansion hN E βb a) :
    Admissible (relEntropy E βb) S := by
  have hπpos := thermal_pos hN E βb
  have hK : 0 < (∑ i, S.V ⟨1, by omega⟩ i ^ 2 / thermal E βb i) / 2 := by
    have hne : S.V ⟨1, by omega⟩ ≠ 0 := S.V.ne_zero _
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have h1 : 0 < S.V ⟨1, by omega⟩ j ^ 2 / thermal E βb j :=
      div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (hπpos j)
    have h2 : S.V ⟨1, by omega⟩ j ^ 2 / thermal E βb j ≤
        ∑ i, S.V ⟨1, by omega⟩ i ^ 2 / thermal E βb i :=
      single_le_sum (fun i _ => div_nonneg (sq_nonneg _) (hπpos i).le) (mem_univ j)
    linarith
  refine ⟨_, fun t => Real.exp_pos _,
    fun x => x ^ 2 * ((∑ i, S.V ⟨1, by omega⟩ i ^ 2 / thermal E βb i) / 2), ?_,
    relEntropy_limit hdb S⟩
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx two_ne_zero) hK

/-- **The criterion and the effect in relative entropy are the same.** -/
theorem criterionIffRelEntropy : CriterionIffRelEntropy := fun _ _ _ _ _ hE hb hdb hS =>
  criterion_iff hE hb hS _ fun S => admissible_relEntropy hdb S

end O12.More
