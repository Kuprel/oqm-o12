module

public import O12.Overlap

/-!
# The triplet reduction for the Markovian Mpemba effect fails (OQM O12)

Avitan, Factor and Gelbwaser-Klimovsky (arXiv:2603.04567) conjectured that an `N`-level system
all of whose triplets violate their three-level conditions shows no Markovian Mpemba effect.
`tripletConjecture_false` refutes this. The counterexample is the four-level system found by
The Omega Institute (trureturing pull request #17892):

* `βb = 1`, energies `0, 1, 2, 64` in units of `log 16`, Boltzmann weights `w = (1, 1/16, 1/256, r)`
  with `r = 16⁻⁶⁴`;
* `μ = (∑ w i g i) / (∑ w i)` for `g = (0, 1, 2/3, 8/15)`;
* downward rates, with levels counted from `0` and `a i j` the rate from `j` to `i`:
  `a 0 1 = 47/48 - μ - 112/25 r`, `a 0 2 = 3/2 - 3/2 μ - 128/25 r`, `a 0 3 = 31/20 - 15/8 μ`,
  `a 1 2 = 1`, `a 1 3 = 3/5`, `a 2 3 = 1/10`; the upward rates follow from detailed balance.

In Lean the energies are `Witness.E` and the rates `Witness.rate`, defined at the end of
`O12/Defs.lean`. The proof has these parts.

* `O12.Witness`: the rates are positive, obey detailed balance, and violate both inequalities of
  Eq. (3) for all four triplets.
* `O12.Spectrum`: the slowest mode has eigenvalue `-1` and left eigenvector `g - μ`; the other two
  nonzero eigenvalues are below `-2`; a mode expansion exists.
* `O12.Overlap`: the overlap of the thermal state with the slowest mode is a rational function of
  `x = 16 ^ (-β)`, larger at `x = 127/128` than at the hotter `x = 1023/1024` and at `x = 1`.

Beyond `Counterexample`, `Witness.global_max` shows that `|b₂|` has a global maximum over all
initial `β ≥ 0` strictly between `0` and `βb`, and `Witness.stationary` that `b₂` has derivative
zero at some such point, which is the form of the criterion in version 2 of the paper. That version
also assumes that the levels are not nearly degenerate; by `Witness.gap` all gaps of the witness are
at least `log 16 / βb`. The statements of version 2 of this package that use these facts
(`counterexampleGlobalMax`, `counterexampleStationary`, `tripletConjectureV2_false` and others) are
proved in `O12/MainMore.lean`.

Credits: the conjecture is due to Avitan, Factor and Gelbwaser-Klimovsky (arXiv:2603.04567), and
the counterexample, with the energies and rates above, to The Omega Institute (trureturing pull
request #17892). This package proves in Lean that the counterexample works.
-/

open Matrix Finset

@[expose] public noncomputable section

namespace O12

namespace Witness

/-- In every mode expansion, `|b₂(β)|` is a positive multiple of `|f · Π(β)|`. -/
theorem slowOverlap_eq (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ c, 0 < c ∧ ∀ β, S.slowOverlap β = c * |slow (thermal E β)| := by
  obtain ⟨c, hc, h⟩ := b_eq S
  refine ⟨|c|, abs_pos.2 hc, fun β => ?_⟩
  rw [← abs_mul, ← h]
  rfl

/-- For the witness, the maximum of `|b₂|` over all initial inverse temperatures `β ≥ 0` is attained
strictly between `0` and the bath's `βb = 1`. -/
theorem global_max (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ β, 0 < β ∧ β < 1 ∧ ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β := by
  obtain ⟨c, hc, h⟩ := slowOverlap_eq S
  obtain ⟨β, h0, h1, -, h2⟩ := exists_max
  refine ⟨β, h0, h1, fun β' hβ' => ?_⟩
  rw [h, h]
  exact mul_le_mul_of_nonneg_left ((h2 β' hβ').trans (le_abs_self _)) hc.le

/-- For the witness, `|b₂|` has a local maximum strictly between `0` and `βb = 1`. -/
theorem local_max (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ β, 0 < β ∧ β < 1 ∧ IsLocalMax S.slowOverlap β := by
  obtain ⟨β, h0, h1, h⟩ := global_max S
  exact ⟨β, h0, h1, Filter.mem_of_superset (Ioi_mem_nhds h0) fun β' hβ' => h β' (le_of_lt hβ')⟩

/-- For the witness, there are two states hotter than the bath of which the hotter one has the
smaller `|b₂|`. -/
theorem hotter_smaller (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ β₁ β₂, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < 1 ∧ S.slowOverlap β₁ < S.slowOverlap β₂ := by
  obtain ⟨c, hc, h⟩ := slowOverlap_eq S
  obtain ⟨β₁, β₂, h0, h1, h2, h3⟩ := exists_pair
  refine ⟨β₁, β₂, h0, h1, h2, ?_⟩
  rw [h, h]
  exact mul_lt_mul_of_pos_left h3 hc

/-- For the witness, `b₂` is nonzero and has derivative zero at a point strictly between `0` and
`βb = 1`: the criterion of version 2 of the paper. -/
theorem stationary (S : ModeExpansion (by norm_num) E 1 rate) :
    ∃ β, 0 < β ∧ β < 1 ∧ S.b 1 β ≠ 0 ∧ HasDerivAt (S.b 1) 0 β := by
  obtain ⟨c, hc, h⟩ := b_eq S
  obtain ⟨β, h0, h1, h2, h3⟩ := exists_max
  have hd := (differentiable_slow β).hasDerivAt
  have hm : IsLocalMax (fun β' => slow (thermal E β')) β :=
    Filter.mem_of_superset (Ioi_mem_nhds h0) fun β' hβ' =>
      (le_abs_self _).trans (h3 β' (le_of_lt hβ'))
  rw [hm.deriv_eq_zero] at hd
  refine ⟨β, h0, h1, ?_, ?_⟩
  · rw [h]
    exact mul_ne_zero hc h2.ne'
  · rw [show S.b 1 = fun β' => c * slow (thermal E β') from funext h]
    simpa using hd.const_mul c

end Witness

/-- **The counterexample**: the four-level system `Witness.E`, `Witness.rate` with `βb = 1`. -/
theorem counterexample : Counterexample :=
  ⟨Witness.E, 1, Witness.rate, Witness.strictMono_E, one_pos, Witness.rate_pos,
    Witness.detailedBalance, Witness.triplets, Witness.nonempty_modeExpansion,
    fun S => ⟨Witness.local_max S, Witness.hotter_smaller S⟩⟩

/-- **OQM O12, refuted.** The triplet conjecture is false, already for four levels. -/
theorem tripletConjecture_false : ¬ TripletConjecture := by
  obtain ⟨E, βb, a, hE, hb, ha, hd, ht, ⟨S⟩, hS⟩ := counterexample
  intro hc
  obtain ⟨⟨β, h0, h1, h2⟩, -⟩ := hS S
  exact hc 4 (by norm_num) E βb a hE hb ha hd ht ⟨S, β, h0, h1.ne, h2⟩

end O12
