module

public import Mathlib

/-!
# Challenge: the triplet reduction for the Markovian Mpemba effect fails (OQM O12)

Avitan, Factor and Gelbwaser-Klimovsky (arXiv:2603.04567) conjectured that an `N`-level system
relaxing under a Pauli master equation with detailed balance shows no Markovian Mpemba effect
(Lu and Raz: `|b₂|`, as a function of the initial inverse temperature, has a maximum at some
`β ≠ βb`; `MpembaEffect` reads this as a local maximum at some `β > 0`) if every triplet of its
levels violates their three-level conditions (Eq. (3)).
This is `TripletConjecture`, OQM problem O12. A four-level system found by The Omega Institute
(trureturing pull request #17892) refutes it. `Counterexample` says that there are four levels and
positive rates with detailed balance, all of whose triplets violate the conditions, for which a
mode expansion exists and in every mode expansion `|b₂|` has a local maximum strictly between `0`
and `βb`. `tripletConjecture_false` says that the conjecture is false.

Version 2 of this package adds twenty theorems about the same objects, at the end of the file: the
time evolution `p(t) = exp (t M) p(0)` of the master equation, and the effect defined through the
distance of `p(t)` from equilibrium, which is equivalent to the `|b₂|` criterion for every norm and
for the relative entropy; the stronger readings of "has a maximum" (a global maximum, and the
stationary-point criterion of version 2 of the paper); that a local maximum of `|b₂|` is strict, so
that a plateau does not count; the conjecture as version 2 of the paper states it, for levels that
are not nearly degenerate, refuted under each of these readings; and the figures quoted for the
witness. Their definitions follow those of version 1.

The definitions below are copied without change from `O12/Defs.lean`; this file adds the
twenty-two theorems. Each `sorry` marks a statement to be proved; it is not a proof.
`Solution.lean` imports `O12/Main.lean`, which proves the first two theorems, and
`O12/MainMore.lean`, which proves the other twenty, from the same definitions.
-/

open Matrix Finset

@[expose] public noncomputable section

namespace O12

variable {N : ℕ}

/-- The generator of Eq. (1), where `a i j` is the transition rate from level `j` to level `i`:
`M i j = a i j` for `i ≠ j`, and `M j j = -∑_{l ≠ j} a l j`. -/
def generator (a : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then -∑ l ∈ univ.erase j, a l j else a i j

/-- Detailed balance at the bath's inverse temperature: `a j i = a i j · exp(-βb (E j - E i))`. -/
def DetailedBalance (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, a j i = a i j * Real.exp (-βb * (E j - E i))

/-- The thermal state `Π(β)`. -/
def thermal (E : Fin N → ℝ) (β : ℝ) : Fin N → ℝ :=
  fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

/-- The three-level conditions of Eq. (3) for the levels `- = m`, `0 = z`, `+ = p`, with the
original rates: with `k = (a₋₊ + a₀₊) / (a₋₀ (1 + exp(-βb (E₀ - E₋))))` and
`C_{ij} = 1 + exp(-βb (E i - E j)) / 2`,
* `a₋₊ C₊₋ - a₀₊ C₊₀ > a₋₀ (1 - exp(-βb (E₀ - E₋)))` when `k ≥ 1`;
* `a₋₊ exp(-βb (E₀ - E₋)) > a₀₊` when `k ≤ 1`. -/
def TripletCondition (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) (m z p : Fin N) : Prop :=
  let C : Fin N → Fin N → ℝ := fun i j => 1 + Real.exp (-βb * (E i - E j)) / 2
  let k : ℝ := (a m p + a z p) / (a m z * (1 + Real.exp (-βb * (E z - E m))))
  (1 ≤ k ∧ a m p * C p m - a z p * C p z > a m z * (1 - Real.exp (-βb * (E z - E m)))) ∨
  (k ≤ 1 ∧ a m p * Real.exp (-βb * (E z - E m)) > a z p)

-- The option keeps the proofs `by omega` of the next two declarations in the public scope, so that
-- their auxiliary lemmas get the same public names in `O12/Defs.lean` and in `Challenge.lean`, as
-- Comparator requires. A proof inside a definition does not change what the definition means.
set_option backward.proofsInPublic true in
/-- The expansion of thermal states in the modes of the generator, Eq. (2). The mode `V k` has
eigenvalue `eig k`, the eigenvalues are ordered `0 = λ₁ > λ₂ > λ₃ ≥ ⋯ ≥ λ_N` (the index `0` is
mode 1), and `Π(β) = Π(βb) + ∑_{k ≥ 2} b_k(β) V_k` for every `β`. -/
structure ModeExpansion (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) where
  eig : Fin N → ℝ
  V : Module.Basis (Fin N) ℝ (Fin N → ℝ)
  b : Fin N → ℝ → ℝ
  eigenvector : ∀ k, generator a *ᵥ V k = eig k • V k
  antitone : Antitone eig
  first : eig ⟨0, by omega⟩ = 0
  second : eig ⟨1, by omega⟩ < 0
  third : eig ⟨2, by omega⟩ < eig ⟨1, by omega⟩
  expansion : ∀ β, thermal E β = thermal E βb + ∑ k ∈ univ.erase ⟨0, by omega⟩, b k β • V k

set_option backward.proofsInPublic true in
/-- The overlap `|b₂(β)|` of the thermal state at `β` with the slowest mode. -/
def ModeExpansion.slowOverlap {hN : 3 ≤ N} {E : Fin N → ℝ} {βb : ℝ} {a : Fin N → Fin N → ℝ}
    (S : ModeExpansion hN E βb a) (β : ℝ) : ℝ := |S.b ⟨1, by omega⟩ β|

/-- The Markovian Mpemba effect, by the criterion of Lu and Raz: `|b₂|`, as a function of the
initial inverse temperature, has a maximum at some `β ≠ βb`. Here this is read as a local maximum
(`IsLocalMax`, not necessarily strict) at some `β > 0` with `β ≠ βb`, in some mode expansion. -/
def MpembaEffect (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) : Prop :=
  ∃ S : ModeExpansion hN E βb a, ∃ β, 0 < β ∧ β ≠ βb ∧ IsLocalMax S.slowOverlap β

/-- **OQM O12.** If every triplet of an `N`-level system violates the three-level conditions, the
system shows no Markovian Mpemba effect. -/
def TripletConjecture : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) → ¬ MpembaEffect hN E βb a

/-- The counterexample in full: four levels and positive rates with detailed balance, all of whose
triplets violate the conditions, for which a mode expansion exists, and such that in every mode
expansion `|b₂|` has a local maximum strictly between `0` and `βb`; moreover some initial state is
hotter than another, both hotter than the bath, and has strictly the smaller overlap with the
slowest mode. -/
def Counterexample : Prop :=
  ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    ∀ S : ModeExpansion (by norm_num) E βb a,
      (∃ β, 0 < β ∧ β < βb ∧ IsLocalMax S.slowOverlap β) ∧
      ∃ β₁ β₂, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < βb ∧ S.slowOverlap β₁ < S.slowOverlap β₂

/-! ## Version 2 of the package: the witness and the further statements

These statements were added in version 2 of this package. They follow those of version 1, with the
same text and in the same order in `O12/Defs.lean` and in `Challenge.lean`, so that Lean elaborates
them identically in both files. This matters because Lean names an auxiliary proof inside a
definition (for example the proof behind a numeral such as `16`) after the first definition of the
file that needs it, and Comparator compares these names.

First come the energies `Witness.E` and the rates `Witness.rate` of the four-level witness of The
Omega Institute (trureturing pull request #17892), with the numbers they are built from, because
`DefsMore.WitnessFigures` mentions them. `O12/Witness.lean` proves their properties.

Then, in the namespace `O12.DefsMore`, the further statements. The statement of version 1 of the
package defines the Markovian Mpemba effect by the `|b₂|` criterion of the catalogue entry, read as
a local maximum. The statements below say, for the same objects, what the catalogue entry records
and the source proves beyond that reading; `O12/MainMore.lean` proves one theorem per proposition.
The source is Avitan, Factor and Gelbwaser-Klimovsky, "Necessary conditions for the Markovian
Mpemba effect", arXiv:2603.04567v2, cited below as "the paper".

1. The time evolution. The paper (Results, "N-level system thermalization"): "thermalization ...
   is described by a secular Markovian Master equation for the state populations:
   `ṗ(t) = M p(t)`". Here `flow a t p₀ = exp (t M) p₀` (`MasterEquation`), its mode expansion
   (`FlowModeExpansion`), the slowest mode (`SlowestMode`), and the effect defined through the
   distance of `p(t)` from equilibrium (`MpembaEffectDist`), shown equivalent to the registered
   `|b₂|` criterion for every norm and for the relative entropy (`CriterionIffNorm`,
   `CriterionIffRelEntropy`), and shown by the witness (`CounterexampleDist`).
2. The stronger readings of "has a maximum": a global maximum (`CounterexampleGlobalMax`) and a
   stationary point with `b₂ ≠ 0` (`CounterexampleStationary`). The three counterexamples also
   record the gap condition of version 2 of the paper (item 4).
3. No plateau: a local maximum of `|b₂|` is strict, with `b₂ ≠ 0` and `db₂/dβ = 0`
   (`NoPlateau`), and on each side of `βb` it exists exactly when two states on that side are
   ordered the wrong way (`LocalMaxIffPair`).
4. Version 2 of the paper assumes levels that are not nearly degenerate (`TripletConjectureV2`, and
   its variants for the global maximum and for distances). Read relative to the rates instead of
   `kT_b`: `CounterexampleRateGap`.
5. The figures quoted for the witness (`WitnessFigures`), about `Witness.E` and `Witness.rate`.
-/

namespace Witness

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

end Witness

open Filter Topology

namespace DefsMore

/-! ### 1. The time evolution -/

/-- The populations at time `t` of the master equation `ṗ(t) = M p(t)` of the paper (Results,
"N-level system thermalization"), with `M = generator a` of Eq. (1), started at `p(0) = p₀`:
`p(t) = exp (t M) p₀`, with Mathlib's exponential of matrices. -/
def flow (a : Fin N → Fin N → ℝ) (t : ℝ) (p₀ : Fin N → ℝ) : Fin N → ℝ :=
  NormedSpace.exp (t • generator a) *ᵥ p₀

/-- `p` solves the master equation `ṗ(t) = M p(t)` for all times `t ≥ 0` (one-sided at `t = 0`). -/
def IsMasterSolution (a : Fin N → Fin N → ℝ) (p : ℝ → Fin N → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt p (generator a *ᵥ p t) (Set.Ici 0) t

/-- `flow a · p₀` is a solution of the master equation with `p(0) = p₀`, and the only one. -/
def MasterEquation : Prop :=
  ∀ (N : ℕ) (a : Fin N → Fin N → ℝ) (p₀ : Fin N → ℝ),
    IsMasterSolution a (fun t => flow a t p₀) ∧ flow a 0 p₀ = p₀ ∧
      ∀ p : ℝ → Fin N → ℝ, IsMasterSolution a p → p 0 = p₀ → ∀ t, 0 ≤ t → p t = flow a t p₀

set_option backward.proofsInPublic true in
/-- The mode expansion of the time evolution: in every mode expansion of Eq. (2), the state at time
`t` that starts in the thermal state `Π(β)` is `Π(βb) + ∑_{k ≥ 2} b_k(β) e^{λ_k t} V_k`, the
expansion of the catalogue entry. Detailed balance makes `Π(βb)` stationary. -/
def FlowModeExpansion : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    DetailedBalance E βb a → ∀ (S : ModeExpansion hN E βb a) (β t : ℝ),
      flow a t (thermal E β) = thermal E βb +
        ∑ k ∈ univ.erase ⟨0, by omega⟩, (S.b k β * Real.exp (S.eig k * t)) • S.V k

set_option backward.proofsInPublic true in
/-- `b₂` is the coefficient of the slowest mode: the paper says "For `0 > λ₂ > λ₃`, and `b₂ ≠ 0`,
`b₂` is the overlap of the initial state with the slowest mode. This mode determines the asymptotic
dynamics, whose dependence on the initial state is determined by `b₂`." Precisely,
`e^{-λ₂ t} (p(t) - Π(βb)) → b₂(β) V₂` as `t → ∞`, in every mode expansion. -/
def SlowestMode : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    DetailedBalance E βb a → ∀ (S : ModeExpansion hN E βb a) (β : ℝ),
      Tendsto (fun t => Real.exp (-S.eig ⟨1, by omega⟩ * t) •
          (flow a t (thermal E β) - thermal E βb))
        atTop (𝓝 (S.b ⟨1, by omega⟩ β • S.V ⟨1, by omega⟩))

/-- **The Markovian Mpemba effect, in terms of the time evolution.** The paper (abstract): "The
Mpemba effect is a thermodynamic anomaly in which a system farther away in temperature from
equilibrium thermalizes before one that is initially closer." Here `D p` is the distance of a state
`p` from equilibrium. There are two thermal initial states at inverse temperatures `βfar, βnear > 0`
on the same side of the bath, `βfar` farther from `βb` (both hotter than the bath: the direct
effect; both colder: the inverse effect), and from some time on the state that started at `βfar` is
strictly closer to equilibrium than the other. The paper adds that the `|b₂|` criterion "holds for
any distance definition that always contracts with time, increases with initial temperature, and is
continuous and convex", and fixes no particular distance. The definition does not require the
state at `βfar` to start farther from equilibrium in `D` as well: for a general norm that need not
hold; for the relative entropy it does, and `CounterexampleDist` proves it for the `L¹` distance. -/
def MpembaEffectDist (D : (Fin N → ℝ) → ℝ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) :
    Prop :=
  ∃ βfar βnear, 0 < βfar ∧ 0 < βnear ∧ (βfar < βnear ∧ βnear < βb ∨ βb < βnear ∧ βnear < βfar) ∧
    ∀ᶠ t in atTop, D (flow a t (thermal E βfar)) < D (flow a t (thermal E βnear))

/-- A seminorm on `ℝ^N` that vanishes only at `0`, that is, a norm. -/
def IsNorm (ν : Seminorm ℝ (Fin N → ℝ)) : Prop := ∀ x, ν x = 0 → x = 0

/-- The distance `ν (p - Π(βb))` of `p` from equilibrium in a norm `ν`. -/
def normDist (ν : Seminorm ℝ (Fin N → ℝ)) (E : Fin N → ℝ) (βb : ℝ) (p : Fin N → ℝ) : ℝ :=
  ν (p - thermal E βb)

/-- The `L¹` distance `∑ i |p i - Π(βb) i|` of `p` from equilibrium. -/
def l1Dist (E : Fin N → ℝ) (βb : ℝ) (p : Fin N → ℝ) : ℝ := ∑ i, |p i - thermal E βb i|

/-- The relative entropy `∑ i p i log (p i / Π(βb) i)` of `p` with respect to equilibrium, the
entropic distance of Lu and Raz (PNAS 114, 5083 (2017)). -/
def relEntropy (E : Fin N → ℝ) (βb : ℝ) (p : Fin N → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / thermal E βb i)

/-- **The `|b₂|` criterion is the effect in terms of the time evolution, for every norm.** For
increasing energies, `βb > 0`, detailed balance and a mode expansion, the registered `MpembaEffect`
holds if and only if `MpembaEffectDist` holds for the distance of a norm, whichever norm. -/
def CriterionIffNorm : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → DetailedBalance E βb a → Nonempty (ModeExpansion hN E βb a) →
      ∀ ν : Seminorm ℝ (Fin N → ℝ), IsNorm ν →
        (MpembaEffect hN E βb a ↔ MpembaEffectDist (normDist ν E βb) E βb a)

/-- The same equivalence for the relative entropy. -/
def CriterionIffRelEntropy : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → DetailedBalance E βb a → Nonempty (ModeExpansion hN E βb a) →
      (MpembaEffect hN E βb a ↔ MpembaEffectDist (relEntropy E βb) E βb a)

/-- **The counterexample, in terms of the time evolution.** Four levels, positive rates with
detailed balance, all triplets violating Eq. (3), every level gap at least `log 16` in units of
`1/βb` (version 2's assumption, see `TripletConjectureV2`), a mode expansion, and two initial states
hotter than the bath, `0 < βh < βc < βb`, such that the hotter one starts farther from equilibrium
in the `L¹` distance and, from some time on, is strictly closer to equilibrium in the `L¹`
distance, in every norm and in relative entropy. -/
def CounterexampleDist : Prop :=
  ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    (∀ i j : Fin 4, i < j → Real.log 16 ≤ βb * (E j - E i)) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    ∃ βh βc, 0 < βh ∧ βh < βc ∧ βc < βb ∧
      l1Dist E βb (thermal E βc) < l1Dist E βb (thermal E βh) ∧
      (∀ᶠ t in atTop,
        l1Dist E βb (flow a t (thermal E βh)) < l1Dist E βb (flow a t (thermal E βc))) ∧
      (∀ ν : Seminorm ℝ (Fin 4 → ℝ), IsNorm ν → ∀ᶠ t in atTop,
        normDist ν E βb (flow a t (thermal E βh)) < normDist ν E βb (flow a t (thermal E βc))) ∧
      ∀ᶠ t in atTop,
        relEntropy E βb (flow a t (thermal E βh)) < relEntropy E βb (flow a t (thermal E βc))

/-- The triplet conjecture with the effect defined through the time evolution, in its weakest form:
the system shows no effect in at least one norm. -/
def TripletConjectureNorm : Prop :=
  ∀ (N : ℕ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    3 ≤ N → StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ∃ ν : Seminorm ℝ (Fin N → ℝ), IsNorm ν ∧ ¬ MpembaEffectDist (normDist ν E βb) E βb a

/-- The triplet conjecture with the effect defined through the relative entropy of `p(t)`. -/
def TripletConjectureRelEntropy : Prop :=
  ∀ (N : ℕ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    3 ≤ N → StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectDist (relEntropy E βb) E βb a

/-! ### 2. Stronger readings of "has a maximum" -/

/-- The effect under the strongest reading of "`|b₂|` has a maximum at some `β_in ≠ β_b`": in some
mode expansion the maximum of `|b₂|` over all `β ≥ 0` is attained at some `β > 0`, `β ≠ βb`. -/
def MpembaEffectGlobalMax (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) : Prop :=
  ∃ S : ModeExpansion hN E βb a, ∃ β, 0 < β ∧ β ≠ βb ∧
    ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β

set_option backward.proofsInPublic true in
/-- The effect under the criterion of version 2 of the paper (Results, "N-level system
thermalization"): "For `0>λ₂>λ₃`, and `b₂≠0`, ... the necessary condition for Mpemba is
`db₂/dβ_in = 0` for `β_in ≠ β_b`. ... Here, we adopt this conventional Mpemba criterion." -/
def MpembaEffectStationary (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) :
    Prop :=
  ∃ S : ModeExpansion hN E βb a, ∃ β, 0 < β ∧ β ≠ βb ∧ S.b ⟨1, by omega⟩ β ≠ 0 ∧
    HasDerivAt (S.b ⟨1, by omega⟩) 0 β

/-- The triplet conjecture with the global-maximum reading of the effect. -/
def TripletConjectureGlobalMax : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) → ¬ MpembaEffectGlobalMax hN E βb a

/-- The triplet conjecture with the stationary-point criterion of version 2 of the paper. -/
def TripletConjectureStationary : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectStationary hN E βb a

/-- The counterexample under the global-maximum reading: every level gap is at least `log 16` in
units of `1/βb` (version 2's assumption), and in every mode expansion the maximum of `|b₂|` over all
`β ≥ 0` is attained strictly between `0` and `βb`. -/
def CounterexampleGlobalMax : Prop :=
  ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    (∀ i j : Fin 4, i < j → Real.log 16 ≤ βb * (E j - E i)) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    ∀ S : ModeExpansion (by norm_num) E βb a,
      ∃ β, 0 < β ∧ β < βb ∧ ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β

/-- The counterexample under the criterion of version 2: every level gap is at least `log 16` in
units of `1/βb` (version 2's assumption), and in every mode expansion `b₂ ≠ 0` and `db₂/dβ = 0` at a
point strictly between `0` and `βb`, at which `|b₂|` also attains its maximum over all `β ≥ 0`. -/
def CounterexampleStationary : Prop :=
  ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    (∀ i j : Fin 4, i < j → Real.log 16 ≤ βb * (E j - E i)) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    ∀ S : ModeExpansion (by norm_num) E βb a,
      ∃ β, 0 < β ∧ β < βb ∧ S.b 1 β ≠ 0 ∧ HasDerivAt (S.b 1) 0 β ∧
        ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β

/-! ### 3. No plateau -/

set_option backward.proofsInPublic true in
/-- **A plateau cannot satisfy the reading of `MpembaEffect`.** For distinct energies and any mode
expansion, `|b₂|` is constant on no open interval, and every local maximum of `|b₂|` is at some
`β ≠ βb`, is strict, and has `b₂ ≠ 0` and `db₂/dβ = 0`. -/
def NoPlateau : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → ∀ S : ModeExpansion hN E βb a,
      (∀ l u, l < u → ∀ c, ¬ ∀ β ∈ Set.Ioo l u, S.slowOverlap β = c) ∧
      ∀ β, IsLocalMax S.slowOverlap β →
        β ≠ βb ∧ S.b ⟨1, by omega⟩ β ≠ 0 ∧ HasDerivAt (S.b ⟨1, by omega⟩) 0 β ∧
          ∀ᶠ β' in 𝓝[≠] β, S.slowOverlap β' < S.slowOverlap β

/-- On each side of `βb`, `|b₂|` has a local maximum exactly when two initial states on that side
have strictly the smaller `|b₂|` at the one farther from `βb` (for distinct energies, any mode
expansion). -/
def LocalMaxIffPair : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → ∀ S : ModeExpansion hN E βb a,
      ((∃ β, 0 < β ∧ β < βb ∧ IsLocalMax S.slowOverlap β) ↔
        ∃ β₁ β₂, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < βb ∧ S.slowOverlap β₁ < S.slowOverlap β₂) ∧
      ((∃ β, βb < β ∧ IsLocalMax S.slowOverlap β) ↔
        ∃ β₁ β₂, βb < β₂ ∧ β₂ < β₁ ∧ S.slowOverlap β₁ < S.slowOverlap β₂)

/-! ### 4. Version 2 of the paper: levels not nearly degenerate -/

/-- **The conjecture as version 2 of the paper states it.** The paper (Results, "N-level system
thermalization"): "We consider a non-degenerate N−level system with energy levels
`{E_1<E_2,...<E_N}`. We further assume that energy levels are also not nearly degenerate." and
("Numerics for baths at any temperature") "we conjecture that if for an N−level system, all its
triplets violate (3), then the N−level system does not experience the Mpemba effect", with the
criterion of `MpembaEffectStationary`. The paper does not quantify "nearly degenerate"; its
numerics (Supporting Information, "Figure 2 Numerics") "impose a minimal energy gap of
`E_{i+1}−E_i=0.1` to avoid nearly degenerate systems", with `β_b E_i` between `0` and `1` ("expanded
up to 5" for colder baths). Here the assumption is that every gap is at least `δ` in units of
`1/βb`. -/
def TripletConjectureV2 (δ : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j : Fin N, i < j → δ ≤ βb * (E j - E i)) →
    (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectStationary hN E βb a

/-- The witness meets the non-degeneracy assumption with every threshold up to `log 16 ≈ 2.77`
(the paper's numerics use `0.1`), so version 2's conjecture is false for each such threshold. -/
def TripletConjectureV2False : Prop := ∀ δ ≤ Real.log 16, ¬ TripletConjectureV2 δ

/-- Version 2's conjecture, with its gap assumption, under the global-maximum reading of the effect
(the weakest form of the conjecture among the `|b₂|` readings). -/
def TripletConjectureV2GlobalMax (δ : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j : Fin N, i < j → δ ≤ βb * (E j - E i)) →
    (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectGlobalMax hN E βb a

/-- Version 2's conjecture, with its gap assumption, with the effect defined through the distance
of `p(t)` in a norm, in its weakest form: the system shows no effect in at least one norm. -/
def TripletConjectureV2Norm (δ : ℝ) : Prop :=
  ∀ (N : ℕ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    3 ≤ N → StrictMono E → 0 < βb → (∀ i j : Fin N, i < j → δ ≤ βb * (E j - E i)) →
    (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ∃ ν : Seminorm ℝ (Fin N → ℝ), IsNorm ν ∧ ¬ MpembaEffectDist (normDist ν E βb) E βb a

/-- Version 2's conjecture, with its gap assumption, with the effect defined through the relative
entropy of `p(t)`. -/
def TripletConjectureV2RelEntropy (δ : ℝ) : Prop :=
  ∀ (N : ℕ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    3 ≤ N → StrictMono E → 0 < βb → (∀ i j : Fin N, i < j → δ ≤ βb * (E j - E i)) →
    (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectDist (relEntropy E βb) E βb a

/-- Version 2's conjecture is false under the global-maximum reading, for every gap threshold up to
`log 16`. -/
def TripletConjectureV2GlobalMaxFalse : Prop := ∀ δ ≤ Real.log 16, ¬ TripletConjectureV2GlobalMax δ

/-- Version 2's conjecture is false with the effect defined through norms, for every gap threshold
up to `log 16`. -/
def TripletConjectureV2NormFalse : Prop := ∀ δ ≤ Real.log 16, ¬ TripletConjectureV2Norm δ

/-- Version 2's conjecture is false with the effect defined through the relative entropy, for every
gap threshold up to `log 16`. -/
def TripletConjectureV2RelEntropyFalse : Prop :=
  ∀ δ ≤ Real.log 16, ¬ TripletConjectureV2RelEntropy δ

/-- **"Not nearly degenerate", relative to the rates.** The reason the paper gives for the
assumption is the secular master equation: "thermalization of systems that are neither degenerate
nor nearly degenerate is described by a secular Markovian Master equation". The secular
approximation asks the level gaps to be large compared with the transition rates (`ħ = 1`). For
every `δ` there is a counterexample whose level gaps all exceed `δ` times every transition rate,
with every gap also at least `log 16` in units of `1/βb`, and in every mode expansion `|b₂|` attains
its maximum over `β ≥ 0` at a point strictly between `0` and `βb` where `b₂ ≠ 0` and
`db₂/dβ = 0`; it also shows the effect in every norm and in relative entropy. -/
def CounterexampleRateGap : Prop :=
  ∀ δ : ℝ, ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    (∀ i j : Fin 4, i < j → Real.log 16 ≤ βb * (E j - E i)) ∧
    (∀ i j k l : Fin 4, i < j → δ * a k l < E j - E i) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    (∀ S : ModeExpansion (by norm_num) E βb a,
      ∃ β, 0 < β ∧ β < βb ∧ S.b 1 β ≠ 0 ∧ HasDerivAt (S.b 1) 0 β ∧
        ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β) ∧
    (∀ ν : Seminorm ℝ (Fin 4 → ℝ), IsNorm ν → MpembaEffectDist (normDist ν E βb) E βb a) ∧
    MpembaEffectDist (relEntropy E βb) E βb a

/-! ### 5. The figures quoted for the witness -/

/-- **The figures quoted for the witness** in the package README (caveat 5): "`|b₂|` rises only
about 0.07% above its infinite-temperature value, and the maximum sits at an initial temperature
about 370 times the bath's". For the witness `Witness.E`, `Witness.rate` with `βb = 1`, in every
mode expansion: `|b₂(β)| ≤ 1.0008 |b₂(0)|` for all `β ≥ 0`, `|b₂(β)| > 1.0007 |b₂(0)|` for some
`β > 0`, a maximizer `β > 0` of `|b₂|` over `β ≥ 0` exists, and every such maximizer has
`365 < T_in / T_b = βb / β < 380`. A mode expansion exists. -/
def WitnessFigures : Prop :=
  Nonempty (ModeExpansion (by norm_num) Witness.E 1 Witness.rate) ∧
  ∀ S : ModeExpansion (by norm_num) Witness.E 1 Witness.rate,
    (∀ β, 0 ≤ β → S.slowOverlap β ≤ 10008 / 10000 * S.slowOverlap 0) ∧
    (∃ β, 0 < β ∧ 10007 / 10000 * S.slowOverlap 0 < S.slowOverlap β) ∧
    (∃ β, 0 < β ∧ ∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β) ∧
    ∀ β, 0 ≤ β → (∀ β', 0 ≤ β' → S.slowOverlap β' ≤ S.slowOverlap β) →
      365 < 1 / β ∧ 1 / β < 380

end DefsMore

/-- **The counterexample** of The Omega Institute (trureturing pull request #17892) exists, in the
form `Counterexample`. The `sorry` marks the statement to be proved; it is not a proof.
`O12/Main.lean` proves it with the energies `O12.Witness.E`, the rates `O12.Witness.rate` and
`βb = 1`. -/
theorem counterexample : Counterexample := by
  sorry

/-- **OQM O12, refuted.** The triplet conjecture of Avitan, Factor and Gelbwaser-Klimovsky is false,
already for four levels. The `sorry` marks the statement to be proved; it is not a proof.
`O12/Main.lean` proves it from `counterexample`. -/
theorem tripletConjecture_false : ¬ TripletConjecture := by
  sorry

/-! ### The theorems of version 2

Each `sorry` below marks a statement to be proved; it is not a proof. `O12/MainMore.lean` proves
each theorem, with the same name and statement, from the definitions of `O12/Defs.lean`. -/

/-- `exp (t M) p₀` is the unique solution of the master equation with `p(0) = p₀`. -/
theorem masterEquation : DefsMore.MasterEquation := by
  sorry

/-- The time evolution has the mode expansion `Π(βb) + ∑ b_k e^{λ_k t} V_k`. -/
theorem flowModeExpansion : DefsMore.FlowModeExpansion := by
  sorry

/-- `e^{-λ₂ t} (p(t) - Π(βb)) → b₂ V₂`: `b₂` is the coefficient of the slowest mode. -/
theorem slowestMode : DefsMore.SlowestMode := by
  sorry

/-- The `|b₂|` criterion is the effect in terms of `p(t)`, for every norm. -/
theorem criterionIffNorm : DefsMore.CriterionIffNorm := by
  sorry

/-- The `|b₂|` criterion is the effect in terms of the relative entropy of `p(t)`. -/
theorem criterionIffRelEntropy : DefsMore.CriterionIffRelEntropy := by
  sorry

/-- The witness shows the effect in terms of `p(t)`: `L¹`, every norm, relative entropy. -/
theorem counterexampleDist : DefsMore.CounterexampleDist := by
  sorry

/-- The conjecture is false with the effect defined through the distance of `p(t)` in a norm. -/
theorem tripletConjectureNorm_false : ¬ DefsMore.TripletConjectureNorm := by
  sorry

/-- The conjecture is false with the effect defined through the relative entropy of `p(t)`. -/
theorem tripletConjectureRelEntropy_false : ¬ DefsMore.TripletConjectureRelEntropy := by
  sorry

/-- The counterexample under the global-maximum reading. -/
theorem counterexampleGlobalMax : DefsMore.CounterexampleGlobalMax := by
  sorry

/-- The counterexample under the stationary-point criterion of version 2 of the paper. -/
theorem counterexampleStationary : DefsMore.CounterexampleStationary := by
  sorry

/-- The conjecture is false under the global-maximum reading. -/
theorem tripletConjectureGlobalMax_false : ¬ DefsMore.TripletConjectureGlobalMax := by
  sorry

/-- The conjecture is false under the stationary-point criterion. -/
theorem tripletConjectureStationary_false : ¬ DefsMore.TripletConjectureStationary := by
  sorry

/-- A plateau cannot satisfy the reading: local maxima of `|b₂|` are strict, with `b₂ ≠ 0` and
`db₂/dβ = 0`. -/
theorem noPlateau : DefsMore.NoPlateau := by
  sorry

/-- On each side of `βb`, a local maximum of `|b₂|` exists exactly when two states are ordered the
wrong way. -/
theorem localMaxIffPair : DefsMore.LocalMaxIffPair := by
  sorry

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16` in units of `1/βb`, is false. -/
theorem tripletConjectureV2_false : DefsMore.TripletConjectureV2False := by
  sorry

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false under the
global-maximum reading. -/
theorem tripletConjectureV2GlobalMax_false : DefsMore.TripletConjectureV2GlobalMaxFalse := by
  sorry

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false with the effect defined
through norms. -/
theorem tripletConjectureV2Norm_false : DefsMore.TripletConjectureV2NormFalse := by
  sorry

/-- Version 2's conjecture, with level gaps at least `δ ≤ log 16`, is false with the effect defined
through the relative entropy. -/
theorem tripletConjectureV2RelEntropy_false : DefsMore.TripletConjectureV2RelEntropyFalse := by
  sorry

/-- For every `δ`, a counterexample whose level gaps exceed `δ` times every transition rate. -/
theorem counterexampleRateGap : DefsMore.CounterexampleRateGap := by
  sorry

/-- The witness's `|b₂|` rises by between 0.07% and 0.08% above its value at `β = 0`, and every
maximizer, which exists, has `365 < T_in / T_b < 380`. -/
theorem witnessFigures : DefsMore.WitnessFigures := by
  sorry

end O12
