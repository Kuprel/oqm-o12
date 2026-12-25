module

public import O12.DefsMore
public import O12.Modes

/-!
# No plateau: a local maximum of `|b₂|` is strict, with `b₂ ≠ 0` and `db₂/dβ = 0`

For any mode expansion of a system with distinct energies:

* `b1_formula`: `b₂(β) = φ(Π(β)) - φ(Π(βb))` for the coordinate functional `φ` of the second mode,
  so `b₂(β) = (∑ i c_i e^{-βE_i}) / (∑ j e^{-βE_j}) - const`, a real-analytic function of `β`.
* `exp_indep`: the functions `e^{-βE_i}` with distinct `E_i` are linearly independent on every open
  interval (induction on the number of terms: divide by one exponential and differentiate).
* `b1_not_const`: `b₂` is constant on no open interval. Otherwise `φ` would be a multiple of the
  total weight `1ᵀ`, which vanishes on `V₂` (since `1ᵀ M = 0` and `λ₂ ≠ 0`), while `φ(V₂) = 1`.
* `slow_not_const`, `localMax_props`: hence `|b₂|` has no plateau, and a local maximum of `|b₂|`
  has `b₂ ≠ 0` (so `β ≠ βb`), `db₂/dβ = 0`, and is strict (isolated zeros of analytic functions).
* `localMaxIffPair`: on each side of `βb` a local maximum exists exactly when two states on that
  side have the smaller `|b₂|` at the one farther from `βb`; `exists_localMax_hot` and
  `exists_localMax_cold` need only a non-strict order of the two values.
-/

open Matrix Finset Filter Topology Set O12.DefsMore

@[expose] public noncomputable section

namespace O12.More

/-! ### Linear independence of exponentials -/

/-- The functions `β ↦ e^{-β E i}` with distinct `E i` are linearly independent on every
nonempty open interval. -/
theorem exp_indep {ι : Type*} [DecidableEq ι] (s : Finset ι) (E : ι → ℝ) (hE : InjOn E s)
    {l u : ℝ} (hlu : l < u) :
    ∀ c : ι → ℝ, (∀ β ∈ Ioo l u, ∑ i ∈ s, c i * Real.exp (-β * E i) = 0) → ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro c hc
    have hF : ∀ β ∈ Ioo l u, c j + ∑ i ∈ s, c i * Real.exp (β * (E j - E i)) = 0 := by
      intro β hβ
      have h := hc β hβ
      rw [sum_insert hj] at h
      have h2 : c j + ∑ i ∈ s, c i * Real.exp (β * (E j - E i)) = Real.exp (β * E j) *
          (c j * Real.exp (-β * E j) + ∑ i ∈ s, c i * Real.exp (-β * E i)) := by
        rw [mul_add, mul_sum, mul_left_comm, ← Real.exp_add, show β * E j + -β * E j = 0 by ring,
          Real.exp_zero, mul_one]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
      rw [h2, h, mul_zero]
    have hD : ∀ β ∈ Ioo l u, ∑ i ∈ s, c i * (E j - E i) * Real.exp (-β * E i) = 0 := by
      intro β hβ
      have hd : HasDerivAt (fun β => c j + ∑ i ∈ s, c i * Real.exp (β * (E j - E i)))
          (∑ i ∈ s, c i * (Real.exp (β * (E j - E i)) * (1 * (E j - E i)))) β := by
        refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ => ?_)
        exact (((hasDerivAt_id β).mul_const (E j - E i)).exp).const_mul (c i)
      have h0 : HasDerivAt (fun β => c j + ∑ i ∈ s, c i * Real.exp (β * (E j - E i))) 0 β :=
        (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hβ.1 hβ.2) fun x hx => hF x hx)
      have h1 := hd.unique h0
      have h2 : ∑ i ∈ s, c i * (E j - E i) * Real.exp (-β * E i) = Real.exp (-β * E j) *
          ∑ i ∈ s, c i * (Real.exp (β * (E j - E i)) * (1 * (E j - E i))) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show Real.exp (-β * E i) = Real.exp (-β * E j) * Real.exp (β * (E j - E i)) by
          rw [← Real.exp_add]; ring_nf]
        ring
      rw [h2, h1, mul_zero]
    have hs := ih (hE.mono (Finset.subset_insert _ _)) (fun i => c i * (E j - E i)) hD
    have hcs : ∀ i ∈ s, c i = 0 := fun i hi => by
      have h2 : E j - E i ≠ 0 := fun h => hj (by
        rw [hE (mem_insert_self j s) (mem_insert_of_mem hi) (sub_eq_zero.1 h)]
        exact hi)
      exact (mul_eq_zero.1 (hs i hi)).resolve_right h2
    have hcj : c j = 0 := by
      obtain ⟨β, hβ⟩ := Set.nonempty_Ioo.2 hlu
      have h := hF β hβ
      rwa [sum_eq_zero fun i hi => by rw [hcs i hi, zero_mul], add_zero] at h
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hcj
    · exact hcs i hi

/-! ### The coefficient `b₂` in a mode expansion -/

theorem one_ne_zero' {N : ℕ} (hN : 3 ≤ N) : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
  simp

variable {N : ℕ} {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}

theorem slowOverlap_def (S : ModeExpansion hN E βb a) (β : ℝ) :
    S.slowOverlap β = |S.b ⟨1, by omega⟩ β| := rfl

/-- The columns of a generator sum to zero, so `1ᵀ M v = 0`. -/
theorem total_mulVec (a : Fin N → Fin N → ℝ) (v : Fin N → ℝ) : ∑ i, (generator a *ᵥ v) i = 0 := by
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  simp [← sum_mul, sum_generator]

theorem eig_neg (S : ModeExpansion hN E βb a) {k : Fin N} (hk : k ≠ ⟨0, by omega⟩) :
    S.eig k < 0 := by
  have h1 : (⟨1, by omega⟩ : Fin N) ≤ k := by
    rw [Fin.le_def]
    have := Fin.val_ne_of_ne hk
    simp only at *
    omega
  exact lt_of_le_of_lt (S.antitone h1) S.second

/-- The modes after the first have total weight zero. -/
theorem total_V (S : ModeExpansion hN E βb a) {k : Fin N} (hk : k ≠ ⟨0, by omega⟩) :
    ∑ i, S.V k i = 0 := by
  have h := total_mulVec a (S.V k)
  rw [S.eigenvector k] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_left (eig_neg S hk).ne

/-- The coefficients are the coordinates of `Π(β) - Π(βb)` in the basis of modes. -/
theorem b_eq_repr (S : ModeExpansion hN E βb a) {k : Fin N} (hk : k ≠ ⟨0, by omega⟩) (β : ℝ) :
    S.b k β = S.V.repr (thermal E β - thermal E βb) k := by
  rw [S.expansion β, add_sub_cancel_left, map_sum]
  simp [Finsupp.single_apply, hk]

/-- The coefficients of the coordinate functional of the second mode. -/
def coef (S : ModeExpansion hN E βb a) (i : Fin N) : ℝ :=
  S.V.repr (fun j => if i = j then 1 else 0) ⟨1, by omega⟩

theorem repr_one_apply (S : ModeExpansion hN E βb a) (v : Fin N → ℝ) :
    S.V.repr v ⟨1, by omega⟩ = ∑ i, v i * coef S i := by
  have h := LinearMap.pi_apply_eq_sum_univ (S.V.coord ⟨1, by omega⟩) v
  simp only [Module.Basis.coord_apply, smul_eq_mul] at h
  exact h

/-- `b₂(β)` in closed form. -/
theorem b1_formula (S : ModeExpansion hN E βb a) (β : ℝ) :
    S.b ⟨1, by omega⟩ β = (∑ i, coef S i * Real.exp (-β * E i)) / (∑ j, Real.exp (-β * E j)) -
      ∑ i, thermal E βb i * coef S i := by
  rw [b_eq_repr S (one_ne_zero' hN) β, map_sub, sub_apply, repr_one_apply,
    repr_one_apply]
  congr 1
  simp only [thermal, div_mul_eq_mul_div, ← sum_div]
  simp only [mul_comm]

theorem partition_ne (E : Fin N → ℝ) (hN : 3 ≤ N) (β : ℝ) : ∑ j, Real.exp (-β * E j) ≠ 0 :=
  (sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, mem_univ _⟩).ne'

theorem differentiable_b1 (S : ModeExpansion hN E βb a) : Differentiable ℝ (S.b ⟨1, by omega⟩) := by
  rw [show S.b ⟨1, by omega⟩ = _ from funext (b1_formula S)]
  fun_prop (disch := first | exact partition_ne E hN _ | exact fun x => partition_ne E hN x)

theorem analyticAt_b1 (S : ModeExpansion hN E βb a) (β : ℝ) :
    AnalyticAt ℝ (S.b ⟨1, by omega⟩) β := by
  rw [show S.b ⟨1, by omega⟩ = _ from funext (b1_formula S)]
  fun_prop (disch := first | exact partition_ne E hN _ | exact fun x => partition_ne E hN x)

theorem continuous_slow (S : ModeExpansion hN E βb a) : Continuous S.slowOverlap :=
  (differentiable_b1 S).continuous.abs

/-- `b₂` vanishes at the bath temperature. -/
theorem b1_bath (S : ModeExpansion hN E βb a) : S.b ⟨1, by omega⟩ βb = 0 := by
  rw [b_eq_repr S (one_ne_zero' hN) βb, sub_self, map_zero]
  rfl

theorem coef_V1 (S : ModeExpansion hN E βb a) : ∑ i, S.V ⟨1, by omega⟩ i * coef S i = 1 := by
  rw [← repr_one_apply, S.V.repr_self, Finsupp.single_eq_same]

/-! ### No plateau -/

/-- `b₂` is constant on no nonempty open interval. -/
theorem b1_not_const (hE : StrictMono E) (S : ModeExpansion hN E βb a) {l u : ℝ} (hlu : l < u)
    (C : ℝ) : ¬ ∀ β ∈ Ioo l u, S.b ⟨1, by omega⟩ β = C := by
  intro h
  set C' := C + ∑ i, thermal E βb i * coef S i
  have h1 : ∀ β ∈ Ioo l u, ∑ i, (coef S i - C') * Real.exp (-β * E i) = 0 := by
    intro β hβ
    have h2 := h β hβ
    rw [b1_formula] at h2
    have h3 : (∑ i, coef S i * Real.exp (-β * E i)) / (∑ j, Real.exp (-β * E j)) = C' := by
      simp only [C']
      linarith
    rw [div_eq_iff (partition_ne E hN β)] at h3
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [h3, sub_self]
  have h4 := exp_indep univ E hE.injective.injOn hlu _ h1
  have h5 : ∑ i, S.V ⟨1, by omega⟩ i * coef S i = 0 := by
    have h6 : ∀ i, coef S i = C' := fun i => sub_eq_zero.1 (h4 i (mem_univ i))
    simp only [h6, ← sum_mul]
    rw [total_V S (one_ne_zero' hN), zero_mul]
  rw [coef_V1] at h5
  exact one_ne_zero h5

/-- `|b₂|` is constant on no nonempty open interval. -/
theorem slow_not_const (hE : StrictMono E) (S : ModeExpansion hN E βb a) {l u : ℝ} (hlu : l < u)
    (c : ℝ) : ¬ ∀ β ∈ Ioo l u, S.slowOverlap β = c := by
  intro h
  have hm : (l + u) / 2 ∈ Ioo l u := ⟨by linarith, by linarith⟩
  apply b1_not_const hE S hlu (S.b ⟨1, by omega⟩ ((l + u) / 2))
  intro β hβ
  by_contra hne
  have hb : |S.b ⟨1, by omega⟩ β| = |S.b ⟨1, by omega⟩ ((l + u) / 2)| :=
    (h β hβ).trans (h _ hm).symm
  have hneg : S.b ⟨1, by omega⟩ β = -S.b ⟨1, by omega⟩ ((l + u) / 2) := by
    rcases abs_eq_abs.1 hb with h' | h'
    · exact absurd h' hne
    · exact h'
  have hm0 : S.b ⟨1, by omega⟩ ((l + u) / 2) ≠ 0 := fun h0 => hne (by rw [hneg, h0, neg_zero])
  have hsub : uIcc ((l + u) / 2) β ⊆ Ioo l u := ordConnected_Ioo.uIcc_subset hm hβ
  have h0 : (0 : ℝ) ∈ uIcc (S.b ⟨1, by omega⟩ ((l + u) / 2)) (S.b ⟨1, by omega⟩ β) := by
    rw [hneg, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hm0 with h' | h'
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc (differentiable_b1 S).continuous.continuousOn h0
  have h1 := h ξ (hsub hξ)
  have h2 := h _ hm
  rw [slowOverlap_def, hξ0, abs_zero] at h1
  rw [slowOverlap_def, ← h1] at h2
  exact hm0 (abs_eq_zero.1 h2)

/-- An `∀ᶠ` statement near `β` holds on an open interval around `β`. -/
theorem exists_Ioo {p : ℝ → Prop} {β : ℝ} (h : ∀ᶠ y in 𝓝 β, p y) :
    ∃ ε > 0, ∀ y ∈ Ioo (β - ε) (β + ε), p y := by
  obtain ⟨ε, hε, hy⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun y hy' => hy ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy'.1, hy'.2]

/-- **A local maximum of `|b₂|`** is at some `β ≠ βb`, has `b₂ ≠ 0` and `db₂/dβ = 0`, and is
strict. -/
theorem localMax_props (hE : StrictMono E) (S : ModeExpansion hN E βb a) {β : ℝ}
    (hmax : IsLocalMax S.slowOverlap β) :
    β ≠ βb ∧ S.b ⟨1, by omega⟩ β ≠ 0 ∧ HasDerivAt (S.b ⟨1, by omega⟩) 0 β ∧
      ∀ᶠ β' in 𝓝[≠] β, S.slowOverlap β' < S.slowOverlap β := by
  have hc := (differentiable_b1 S).continuous
  have hb0 : S.b ⟨1, by omega⟩ β ≠ 0 := by
    intro h0
    obtain ⟨ε, hε, hy⟩ := exists_Ioo hmax
    refine slow_not_const hE S (show β - ε < β + ε by linarith) 0 fun y hy' => ?_
    have h1 : S.slowOverlap y ≤ S.slowOverlap β := hy y hy'
    rw [slowOverlap_def S β, h0, abs_zero] at h1
    exact le_antisymm h1 (abs_nonneg _)
  refine ⟨fun h => hb0 (h ▸ b1_bath S), hb0, ?_, ?_⟩
  · have hd := (differentiable_b1 S β).hasDerivAt
    rcases lt_or_gt_of_ne hb0 with hneg | hpos
    · have hev : ∀ᶠ y in 𝓝 β, S.b ⟨1, by omega⟩ y < 0 :=
        hc.continuousAt.eventually_lt continuousAt_const hneg
      have hmin : IsLocalMin (S.b ⟨1, by omega⟩) β := by
        filter_upwards [hmax, hev] with y hy hy'
        rw [slowOverlap_def, slowOverlap_def, abs_of_neg hy', abs_of_neg hneg] at hy
        linarith
      rw [← hmin.hasDerivAt_eq_zero hd]
      exact hd
    · have hev : ∀ᶠ y in 𝓝 β, 0 < S.b ⟨1, by omega⟩ y :=
        continuousAt_const.eventually_lt hc.continuousAt hpos
      have hmax' : IsLocalMax (S.b ⟨1, by omega⟩) β := by
        filter_upwards [hmax, hev] with y hy hy'
        rwa [slowOverlap_def, slowOverlap_def, abs_of_pos hy', abs_of_pos hpos] at hy
      rw [← hmax'.hasDerivAt_eq_zero hd]
      exact hd
  · rcases (analyticAt_b1 S β).eventually_eq_or_eventually_ne
      (analyticAt_const (v := S.b ⟨1, by omega⟩ β)) with h | h
    · exfalso
      obtain ⟨ε, hε, hy⟩ := exists_Ioo h
      exact b1_not_const hE S (show β - ε < β + ε by linarith) _ hy
    · have hsq : 0 < S.b ⟨1, by omega⟩ β * S.b ⟨1, by omega⟩ β := mul_self_pos.2 hb0
      have hsign : ∀ᶠ y in 𝓝 β, 0 < S.b ⟨1, by omega⟩ y * S.b ⟨1, by omega⟩ β :=
        continuousAt_const.eventually_lt (hc.continuousAt.mul continuousAt_const) hsq
      filter_upwards [h, nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hsign] with y hne hle hs
      refine lt_of_le_of_ne hle fun heq => hne ?_
      rw [slowOverlap_def, slowOverlap_def] at heq
      rcases abs_eq_abs.1 heq with h' | h'
      · exact h'
      · rw [h'] at hs
        nlinarith

/-- No plateau, for every system with distinct energies and every mode expansion. -/
theorem noPlateau : NoPlateau := fun _ _ _ _ _ hE S =>
  ⟨fun _ _ hlu c => slow_not_const hE S hlu c, fun _ hmax => localMax_props hE S hmax⟩

/-! ### Local maxima and pairs of states -/

/-- Hot side: two states `β₁ < β₂ < βb` with `|b₂(β₁)| ≤ |b₂(β₂)|` force a local maximum of `|b₂|`
strictly between `β₁` and `βb`. -/
theorem exists_localMax_hot (hE : StrictMono E) (S : ModeExpansion hN E βb a) {β₁ β₂ : ℝ}
    (h0 : 0 < β₁) (h12 : β₁ < β₂) (h2 : β₂ < βb) (hle : S.slowOverlap β₁ ≤ S.slowOverlap β₂) :
    ∃ β, 0 < β ∧ β < βb ∧ IsLocalMax S.slowOverlap β := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (h12.trans h2).le)
    (continuous_slow S).continuousOn
  rw [isMaxOn_iff] at hmax
  have hpos : 0 < S.slowOverlap c := by
    by_contra hle0
    push Not at hle0
    exact slow_not_const hE S (h12.trans h2) 0 fun y hy =>
      le_antisymm ((hmax y ⟨hy.1.le, hy.2.le⟩).trans hle0) (abs_nonneg _)
  have hcb : c ≠ βb := fun h => by
    rw [h, slowOverlap_def, b1_bath, abs_zero] at hpos
    exact lt_irrefl _ hpos
  by_cases hc1 : c = β₁
  · refine ⟨β₂, h0.trans h12, h2, IsMaxOn.isLocalMax (s := Icc β₁ βb) ?_ (Icc_mem_nhds h12 h2)⟩
    rw [isMaxOn_iff]
    intro y hy
    exact (hmax y hy).trans (hc1 ▸ hle)
  · have hlt1 : β₁ < c := lt_of_le_of_ne hc.1 (Ne.symm hc1)
    have hlt2 : c < βb := lt_of_le_of_ne hc.2 hcb
    refine ⟨c, h0.trans hlt1, hlt2, IsMaxOn.isLocalMax (s := Icc β₁ βb) ?_ (Icc_mem_nhds hlt1 hlt2)⟩
    rw [isMaxOn_iff]
    exact hmax

/-- Cold side: two states `βb < β₂ < β₁` with `|b₂(β₁)| ≤ |b₂(β₂)|` force a local maximum of `|b₂|`
strictly between `βb` and `β₁`. -/
theorem exists_localMax_cold (hE : StrictMono E) (S : ModeExpansion hN E βb a) {β₁ β₂ : ℝ}
    (h2 : βb < β₂) (h21 : β₂ < β₁) (hle : S.slowOverlap β₁ ≤ S.slowOverlap β₂) :
    ∃ β, βb < β ∧ IsLocalMax S.slowOverlap β := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (h2.trans h21).le)
    (continuous_slow S).continuousOn
  rw [isMaxOn_iff] at hmax
  have hpos : 0 < S.slowOverlap c := by
    by_contra hle0
    push Not at hle0
    exact slow_not_const hE S (h2.trans h21) 0 fun y hy =>
      le_antisymm ((hmax y ⟨hy.1.le, hy.2.le⟩).trans hle0) (abs_nonneg _)
  have hcb : c ≠ βb := fun h => by
    rw [h, slowOverlap_def, b1_bath, abs_zero] at hpos
    exact lt_irrefl _ hpos
  by_cases hc1 : c = β₁
  · refine ⟨β₂, h2, IsMaxOn.isLocalMax (s := Icc βb β₁) ?_ (Icc_mem_nhds h2 h21)⟩
    rw [isMaxOn_iff]
    intro y hy
    exact (hmax y hy).trans (hc1 ▸ hle)
  · have hlt1 : βb < c := lt_of_le_of_ne hc.1 (Ne.symm hcb)
    have hlt2 : c < β₁ := lt_of_le_of_ne hc.2 hc1
    refine ⟨c, hlt1, IsMaxOn.isLocalMax (s := Icc βb β₁) ?_ (Icc_mem_nhds hlt1 hlt2)⟩
    rw [isMaxOn_iff]
    exact hmax

/-- Near a local maximum of `|b₂|` there are points on both sides with strictly smaller `|b₂|`. -/
theorem exists_lt_of_localMax (hE : StrictMono E) (S : ModeExpansion hN E βb a) {β : ℝ}
    (hmax : IsLocalMax S.slowOverlap β) :
    ∃ ε > 0, ∀ y ∈ Ioo (β - ε) (β + ε), y ≠ β → S.slowOverlap y < S.slowOverlap β := by
  obtain ⟨-, -, -, h⟩ := localMax_props hE S hmax
  rw [eventually_nhdsWithin_iff] at h
  exact exists_Ioo h

theorem localMaxIffPair : LocalMaxIffPair := by
  intro N hN E βb a hE S
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨β, h0, hb, hmax⟩
    obtain ⟨ε, hε, h⟩ := exists_lt_of_localMax hE S hmax
    have hy1 : 0 < max (β / 2) (β - ε / 2) := lt_max_of_lt_left (by linarith)
    have hy2 : max (β / 2) (β - ε / 2) < β := max_lt (by linarith) (by linarith)
    have hy3 : β - ε < max (β / 2) (β - ε / 2) := lt_max_of_lt_right (by linarith)
    exact ⟨_, β, hy1, hy2, hb, h _ ⟨hy3, by linarith⟩ hy2.ne⟩
  · rintro ⟨β₁, β₂, h0, h12, h2, hlt⟩
    exact exists_localMax_hot hE S h0 h12 h2 hlt.le
  · rintro ⟨β, hb, hmax⟩
    obtain ⟨ε, hε, h⟩ := exists_lt_of_localMax hE S hmax
    exact ⟨β + ε / 2, β, hb, by linarith, h _ ⟨by linarith, by linarith⟩ (by linarith)⟩
  · rintro ⟨β₁, β₂, h2, h21, hlt⟩
    exact exists_localMax_cold hE S h2 h21 hlt.le

end O12.More
