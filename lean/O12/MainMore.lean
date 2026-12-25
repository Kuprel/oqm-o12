module

public import O12.MoreWitness
public import O12.MoreNumerics
public import O12.MoreScale

/-!
# OQM O12: the further results, one theorem per proposition of version 2

The propositions are at the end of `O12/Defs.lean` (re-exported by `O12/DefsMore.lean`), in the
namespace `O12.DefsMore`.

Beyond the registered `O12.counterexample` and `O12.tripletConjecture_false` (in `O12/Main.lean`):

1. The time evolution `p(t) = exp (t M) p(0)` of the master equation: it is the unique solution
   (`masterEquation`), it has the mode expansion of the catalogue entry (`flowModeExpansion`), and
   `b₂` is the coefficient of its slowest mode (`slowestMode`). The registered `|b₂|` criterion is
   the effect defined through the distance of `p(t)` from equilibrium, for every norm and for the
   relative entropy (`criterionIffNorm`, `criterionIffRelEntropy`). The witness shows the effect in
   these terms (`counterexampleDist`), so the conjecture is false in them too
   (`tripletConjectureNorm_false`, `tripletConjectureRelEntropy_false`).
2. Stronger readings: global maximum (`counterexampleGlobalMax`,
   `tripletConjectureGlobalMax_false`) and the stationary-point criterion of version 2 of the paper
   (`counterexampleStationary`, `tripletConjectureStationary_false`).
3. No plateau (`noPlateau`, `localMaxIffPair`).
4. Version 2's conjecture with its non-degeneracy assumption, under its own stationary criterion
   (`tripletConjectureV2_false`), the global-maximum reading (`tripletConjectureV2GlobalMax_false`)
   and the distance readings (`tripletConjectureV2Norm_false`,
   `tripletConjectureV2RelEntropy_false`); the counterexamples above record the gap condition. With
   the assumption read relative to the rates: `counterexampleRateGap`.
5. The figures quoted for the witness: `|b₂|` rises by between 0.07% and 0.08% above its
   infinite-temperature value, at an initial temperature between 365 and 380 times the bath's
   (`witnessFigures`).

Credits: the conjecture is due to Avitan, Factor and Gelbwaser-Klimovsky (arXiv:2603.04567), the
`|b₂|` criterion to Lu and Raz, and the counterexample to The Omega Institute (trureturing pull
request #17892).
-/

@[expose] public noncomputable section

namespace O12

/-- `exp (t M) p₀` is the unique solution of the master equation with `p(0) = p₀`. -/
theorem masterEquation : DefsMore.MasterEquation := More.masterEquation

/-- The time evolution has the mode expansion `Π(βb) + ∑ b_k e^{λ_k t} V_k`. -/
theorem flowModeExpansion : DefsMore.FlowModeExpansion := More.flowModeExpansion

/-- `e^{-λ₂ t} (p(t) - Π(βb)) → b₂ V₂`: `b₂` is the coefficient of the slowest mode. -/
theorem slowestMode : DefsMore.SlowestMode := More.slowestMode

/-- The `|b₂|` criterion is the effect in terms of `p(t)`, for every norm. -/
theorem criterionIffNorm : DefsMore.CriterionIffNorm := More.criterionIffNorm

/-- The `|b₂|` criterion is the effect in terms of the relative entropy of `p(t)`. -/
theorem criterionIffRelEntropy : DefsMore.CriterionIffRelEntropy := More.criterionIffRelEntropy

/-- The witness shows the effect in terms of `p(t)`: `L¹`, every norm, relative entropy. -/
theorem counterexampleDist : DefsMore.CounterexampleDist := More.counterexampleDist

/-- The conjecture is false with the effect defined through the distance of `p(t)` in a norm. -/
theorem tripletConjectureNorm_false : ¬ DefsMore.TripletConjectureNorm :=
  More.tripletConjectureNorm_false

/-- The conjecture is false with the effect defined through the relative entropy of `p(t)`. -/
theorem tripletConjectureRelEntropy_false : ¬ DefsMore.TripletConjectureRelEntropy :=
  More.tripletConjectureRelEntropy_false

/-- The counterexample under the global-maximum reading. -/
theorem counterexampleGlobalMax : DefsMore.CounterexampleGlobalMax := More.counterexampleGlobalMax

/-- The counterexample under the stationary-point criterion of version 2 of the paper. -/
theorem counterexampleStationary : DefsMore.CounterexampleStationary :=
  More.counterexampleStationary

/-- The conjecture is false under the global-maximum reading. -/
theorem tripletConjectureGlobalMax_false : ¬ DefsMore.TripletConjectureGlobalMax :=
  More.tripletConjectureGlobalMax_false

/-- The conjecture is false under the stationary-point criterion. -/
theorem tripletConjectureStationary_false : ¬ DefsMore.TripletConjectureStationary :=
  More.tripletConjectureStationary_false

/-- A plateau cannot satisfy the reading: local maxima of `|b₂|` are strict, with `b₂ ≠ 0` and
`db₂/dβ = 0`. -/
theorem noPlateau : DefsMore.NoPlateau := More.noPlateau

/-- On each side of `βb`, a local maximum of `|b₂|` exists exactly when two states are ordered the
wrong way. -/
theorem localMaxIffPair : DefsMore.LocalMaxIffPair := More.localMaxIffPair

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16` in units of `1/βb`, is false. -/
theorem tripletConjectureV2_false : DefsMore.TripletConjectureV2False :=
  More.tripletConjectureV2False

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false under the
global-maximum reading. -/
theorem tripletConjectureV2GlobalMax_false : DefsMore.TripletConjectureV2GlobalMaxFalse :=
  More.tripletConjectureV2GlobalMaxFalse

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false with the effect defined
through norms. -/
theorem tripletConjectureV2Norm_false : DefsMore.TripletConjectureV2NormFalse :=
  More.tripletConjectureV2NormFalse

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false with the effect defined
through the relative entropy. -/
theorem tripletConjectureV2RelEntropy_false : DefsMore.TripletConjectureV2RelEntropyFalse :=
  More.tripletConjectureV2RelEntropyFalse

/-- For every `δ`, a counterexample whose level gaps exceed `δ` times every transition rate. -/
theorem counterexampleRateGap : DefsMore.CounterexampleRateGap := More.counterexampleRateGap

/-- The witness's `|b₂|` rises by between 0.07% and 0.08% above its value at `β = 0`, and every
maximizer, which exists, has `365 < T_in / T_b < 380`. -/
theorem witnessFigures : DefsMore.WitnessFigures := More.witnessFigures

end O12
