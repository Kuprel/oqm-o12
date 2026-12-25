# O12 · The triplet conjecture for the Markovian Mpemba effect is false, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The development
has 15 modules and about 2,840 lines in [lean/O12](lean/O12), with no added axiom, no
`native_decide` and no `sorry` outside the statement file [Challenge.lean](lean/Challenge.lean).
The 22 theorems compared by Comparator depend only on `propext`, `Classical.choice` and
`Quot.sound` ([output/axioms.txt](output/axioms.txt)), and every module passed a replay in Lean's
kernel with `leanchecker` ([output/replay.txt](output/replay.txt)). The counterexample is not new:
The Omega Institute claimed it in October 2026 in a GitHub pull request, with a Lean formalization
of its own. This repository gives a separate Lean proof, stated in the terms of entry
[O12](https://openquantumproblems.com/p/O12) of the Open Quantum Problems catalogue, and does not
use the institute's Lean file.

This is version 2 of the repository. Version 1 proved that the conjecture is false
(`counterexample`, `tripletConjecture_false`), with the effect defined by the `|b₂|` criterion of
the entry. Version 2 adds twenty theorems in new modules: the time evolution of the master equation
and the effect defined through it, the stronger readings of "has a maximum", the absence of
plateaus, the conjecture as version 2 of the paper states it, and the figures quoted for the
witness. It changes no definition or theorem statement of version 1. It moves the definitions of
the witness's energies and rates, unchanged, from O12/Witness.lean to the end of O12/Defs.lean
(caveat 8 explains why).

## The question

An `N`-level system with energies `E₁ < ⋯ < E_N` relaxes under a Pauli master equation `ṗ = M p`.
Here `M_ij = a_ij` for `i ≠ j` and `M_jj = −∑_{l ≠ j} a_lj`, where `a_ij` is the rate from level `j`
to level `i`. The rates obey detailed balance at the bath's inverse temperature `β_b`:
`a_ji = a_ij e^(−β_b (E_j − E_i))`. If the eigenvalues of `M` are `0 = λ₁ > λ₂ > λ₃ ≥ ⋯`, with
eigenvectors `V_k`, a thermal initial state `Π(β_in)` expands as

```text
Π(β_in) = Π(β_b) + ∑_{k ≥ 2} b_k(β_in) V_k .
```

The coefficient `b₂` is the weight of the slowest mode, which dominates the late relaxation.
Following Lu and Raz (2017), the catalogue entry says that a *Markovian Mpemba effect* occurs if and
only if `|b₂|`, as a function of `β_in`, has a maximum at some `β_in ≠ β_b`. A hotter initial state
can then have the smaller weight on the slowest mode, and so be closer to equilibrium at late times.

Avitan, Factor and Gelbwaser-Klimovsky ("Necessary conditions for the Markovian Mpemba effect",
arXiv:2603.04567) derive necessary conditions on the rates of a three-level system for the effect,
their Eq. (3). For `N` levels they apply these conditions to every triplet of levels, keeping the
original rates, and conjecture: **if every triplet violates Eq. (3), the `N`-level system shows no
Markovian Mpemba effect.** They prove this for zero-temperature baths when every triplet violates
Eq. (3) strongly and the eigenvalues of `M` are not degenerate. At finite temperature they support
it by random sampling of 4- to 7-level systems (rates from `0.05` to `1`, `β_b E_i` from `0` to `1`,
and up to `5` in a further check, with a minimal gap `E_{i+1} − E_i = 0.1`; Supporting Information,
numerical details) and by fine-tuned cases, such as equal or zero rates and equal level spacing.
Version 2 of the paper (17 December 2026), posted two months after the pull request described
below, does not discuss the counterexample, and the catalogue entry found no independent
assessment of it. Entry O12 asks to prove or refute the conjecture.

## Why it matters

The conjecture is what lets the paper pass from three levels to `N`: "As long as this conjecture
holds, this implies that the Mpemba effect in any system can be discarded by examining the simple
necessary conditions for 3-level systems." On this basis the paper excludes the effect in `N`-level
systems whose downward rates are all equal, and for bosonic baths with sub-Ohmic, Ohmic and
super-Ohmic (`s ≤ 2`) spectra; its abstract states that "the conjecture rules out the effect for
sub-Ohmic and Ohmic bath spectra for bosonic baths". The counterexample shows that the three-level
test is not valid in general: already for four levels, a system can show the effect although every
triplet violates Eq. (3). It does not show that any of those systems exhibits the effect; their
exclusion for `N` levels loses its general justification but is not refuted. The supplement of the
paper anticipates that counterexamples may be found and asks that they be characterized (how common
they are, their parameter range, whether they are physically realizable and robust) to decide
whether the conjecture remains useful; this repository treats only the one example (caveat 5 below).
According to issue #17871 of The Omega Institute, a later paper of Gelbwaser-Klimovsky
(arXiv:2609.09988v1, §II) already states the triplet reduction as shown; that paper was not read for
this repository.

The result concerns researchers on anomalous relaxation and the Mpemba effect in Markov jump
processes and open quantum systems: the line of work of Lu and Raz (2017) and of Klich, Raz,
Hirschberg and Vucelja ("Mpemba index and anomalous relaxation", Physical Review X 9, 021060
(2019)), reviewed by Teza, Bechhoefer, Lasanta, Raz and Vucelja ("Speedups in nonequilibrium
thermal relaxation: Mpemba and related effects", Physics Reports 1164, 1 (2026)); the paper cites
both. Whether counterexamples exist with moderate parameters remains open.

## The results

Comparator compares 22 theorems ([lean/comparator.json](lean/comparator.json)), all in the
namespace `O12`.

### Version 1: the conjecture is false

The first two theorems are

```lean
theorem O12.counterexample : O12.Counterexample
theorem O12.tripletConjecture_false : ¬ O12.TripletConjecture
```

with these definitions from [Challenge.lean](lean/Challenge.lean), which imports only Mathlib
(namespace `O12`; `ModeExpansion`, `slowOverlap`, `TripletCondition` and the rest are defined there
too):

```lean
def MpembaEffect (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) : Prop :=
  ∃ S : ModeExpansion hN E βb a, ∃ β, 0 < β ∧ β ≠ βb ∧ IsLocalMax S.slowOverlap β

def TripletConjecture : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) → ¬ MpembaEffect hN E βb a

def Counterexample : Prop :=
  ∃ (E : Fin 4 → ℝ) (βb : ℝ) (a : Fin 4 → Fin 4 → ℝ),
    StrictMono E ∧ 0 < βb ∧ (∀ i j, i ≠ j → 0 < a i j) ∧ DetailedBalance E βb a ∧
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) ∧
    Nonempty (ModeExpansion (by norm_num) E βb a) ∧
    ∀ S : ModeExpansion (by norm_num) E βb a,
      (∃ β, 0 < β ∧ β < βb ∧ IsLocalMax S.slowOverlap β) ∧
      ∃ β₁ β₂, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < βb ∧ S.slowOverlap β₁ < S.slowOverlap β₂
```

In words, `tripletConjecture_false` says that the conjecture is false. `counterexample` gives a
four-level system with increasing energies, a bath with `β_b > 0` and positive rates with detailed
balance, such that

1. each of the four triplets violates Eq. (3);
2. a mode expansion exists;
3. in every mode expansion, `|b₂|` has a local maximum at an initial inverse temperature strictly
   between `0` and `β_b`;
4. in every mode expansion, there are two initial states hotter than the bath, `0 < β₁ < β₂ < β_b`,
   of which the hotter one (at `β₁`) has the strictly smaller `|b₂|`.

Since items 3 and 4 hold for every mode expansion, the result does not depend on a choice of
eigenvectors.

### Version 2: the further results

The other twenty theorems are proved in [O12/MainMore.lean](lean/O12/MainMore.lean). Their
propositions are defined in the namespace `O12.DefsMore`, at the end of
[O12/Defs.lean](lean/O12/Defs.lean) and of Challenge.lean, for the same objects as above. Quotations
are from version 2 of the paper (arXiv:2603.04567v2, Results, "N-level system thermalization",
unless another place is named). The central new definitions are

```lean
def flow (a : Fin N → Fin N → ℝ) (t : ℝ) (p₀ : Fin N → ℝ) : Fin N → ℝ :=
  NormedSpace.exp (t • generator a) *ᵥ p₀

def MpembaEffectDist (D : (Fin N → ℝ) → ℝ) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) :
    Prop :=
  ∃ βfar βnear, 0 < βfar ∧ 0 < βnear ∧ (βfar < βnear ∧ βnear < βb ∨ βb < βnear ∧ βnear < βfar) ∧
    ∀ᶠ t in atTop, D (flow a t (thermal E βfar)) < D (flow a t (thermal E βnear))

def MpembaEffectStationary (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ) :
    Prop :=
  ∃ S : ModeExpansion hN E βb a, ∃ β, 0 < β ∧ β ≠ βb ∧ S.b ⟨1, by omega⟩ β ≠ 0 ∧
    HasDerivAt (S.b ⟨1, by omega⟩) 0 β

def TripletConjectureV2 (δ : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N) (E : Fin N → ℝ) (βb : ℝ) (a : Fin N → Fin N → ℝ),
    StrictMono E → 0 < βb → (∀ i j : Fin N, i < j → δ ≤ βb * (E j - E i)) →
    (∀ i j, i ≠ j → 0 < a i j) → DetailedBalance E βb a →
    (∀ i j k, i < j → j < k → ¬ TripletCondition E βb a i j k) →
      ¬ MpembaEffectStationary hN E βb a
```

`flow a t p₀` is `exp(tM) p₀`, with Mathlib's exponential of matrices. `MpembaEffectDist D` is the
effect in the words of the paper's abstract, "a system farther away in temperature from equilibrium
thermalizes before one that is initially closer": two thermal initial states on the same side of
the bath, of which the one farther from `β_b` is, from some time on, strictly closer to equilibrium
in the distance `D`. The theorems:

**The time evolution.** The paper: "thermalization ... is described by a secular Markovian Master
equation for the state populations: `ṗ(t) = M p(t)`".

* `masterEquation`: for every `N` and every rate array, `t ↦ flow a t p₀` solves `ṗ = M p` for
  `t ≥ 0` (one-sided at `t = 0`), starts at `p₀`, and is the only solution on `t ≥ 0` with that
  initial value.
* `flowModeExpansion`: with detailed balance, in every mode expansion, the state that starts in
  `Π(β)` is `Π(β_b) + ∑_{k ≥ 2} b_k(β) e^(λ_k t) V_k` at every time `t`, the expansion of the
  catalogue entry.
* `slowestMode`: with detailed balance, in every mode expansion,
  `e^(−λ₂ t) (p(t) − Π(β_b)) → b₂(β) V₂` as `t → ∞`. This makes precise the paper's "`b₂` is the
  overlap of the initial state with the slowest mode. This mode determines the asymptotic dynamics".

**The effect through the time evolution.**

* `criterionIffNorm`, `criterionIffRelEntropy`: for increasing energies, `β_b > 0`, detailed
  balance and a mode expansion, the `|b₂|` criterion `MpembaEffect` of version 1 holds if and only
  if `MpembaEffectDist` holds for the distance `ν(p − Π(β_b))` of a norm `ν`, whichever norm, and if
  and only if it holds for the relative entropy `∑ᵢ pᵢ log(pᵢ / Π(β_b)ᵢ)`, the entropic distance of
  Lu and Raz.
* `counterexampleDist`: a four-level system with every hypothesis of the conjecture, every level gap
  at least `log 16` in units of `1/β_b`, a mode expansion, and two initial states hotter than the
  bath, `0 < β_h < β_c < β_b`, such that the hotter one starts farther from equilibrium in the `L¹`
  distance and, from some time on, is strictly closer to it in the `L¹` distance, in every norm and
  in relative entropy.
* `tripletConjectureNorm_false`, `tripletConjectureRelEntropy_false`: the conjecture is false with
  the effect defined this way, both in its weakest norm form (the system shows no effect in at least
  one norm) and for the relative entropy.

**Stronger readings of "has a maximum".**

* `counterexampleGlobalMax`: a counterexample with every gap at least `log 16 / β_b` in which, in
  every mode expansion, the maximum of `|b₂|` over all `β ≥ 0` is attained strictly between `0` and
  `β_b`.
* `counterexampleStationary`: the same with, at a point strictly between `0` and `β_b` where `|b₂|`
  attains that maximum, `b₂ ≠ 0` and `db₂/dβ = 0`. This is the criterion that version 2 of the paper
  adopts: "the necessary condition for Mpemba is `db₂/dβ_in = 0` for `β_in ≠ β_b`. ... Here, we
  adopt this conventional Mpemba criterion."
* `tripletConjectureGlobalMax_false`, `tripletConjectureStationary_false`: the conjecture is false
  under each of these readings.

**No plateau.**

* `noPlateau`: for distinct energies and any mode expansion, `|b₂|` is constant on no open interval,
  and every local maximum of `|b₂|` is at some `β ≠ β_b`, is strict, and has `b₂ ≠ 0` and
  `db₂/dβ = 0`.
* `localMaxIffPair`: on each side of `β_b`, `|b₂|` has a local maximum exactly when two initial
  states on that side have strictly the smaller `|b₂|` at the one farther from `β_b`.

**The conjecture as version 2 of the paper states it.** The paper: "We consider a non-degenerate
N−level system with energy levels `{E_1<E_2,...<E_N}`. We further assume that energy levels are also
not nearly degenerate." It does not say how near; its numerics "impose a minimal energy gap of
`E_{i+1}−E_i=0.1` to avoid nearly degenerate systems" (Supporting Information).
`TripletConjectureV2 δ` adds to the conjecture the hypothesis that every gap is at least `δ` in
units of `1/β_b`, with the stationary-point criterion; `TripletConjectureV2GlobalMax δ`,
`TripletConjectureV2Norm δ` and `TripletConjectureV2RelEntropy δ` use the other readings.

* `tripletConjectureV2_false`, `tripletConjectureV2GlobalMax_false`,
  `tripletConjectureV2Norm_false`, `tripletConjectureV2RelEntropy_false`: each of the four is false
  for every `δ ≤ log 16 ≈ 2.77`.
* `counterexampleRateGap`: "not nearly degenerate" relative to the rates, which is what the secular
  master equation needs ("thermalization of systems that are neither degenerate nor nearly
  degenerate is described by a secular Markovian Master equation"; `ħ = 1`). For every `δ` there is
  a counterexample whose level gaps all exceed `δ` times every transition rate, with every gap also
  at least `log 16 / β_b`, in which, in every mode expansion, `|b₂|` attains its maximum over
  `β ≥ 0` strictly between `0` and `β_b` at a point where `b₂ ≠ 0` and `db₂/dβ = 0`, and which shows
  the effect in every norm and in relative entropy. It is the witness with all its rates multiplied
  by one small constant.

**The figures quoted for the witness.**

* `witnessFigures`: for `Witness.E`, `Witness.rate` and `β_b = 1`, a mode expansion exists, and in
  every mode expansion `|b₂(β)| ≤ 1.0008 |b₂(0)|` for all `β ≥ 0`, `|b₂(β)| > 1.0007 |b₂(0)|` for
  some `β > 0`, a maximizer `β > 0` of `|b₂|` over `β ≥ 0` exists, and every maximizer has
  `365 < T_in / T_b = β_b / β < 380`.

## The counterexample

The proof uses the four-level system of The Omega Institute's pull request. In Lean the levels are
numbered from 0, in the paper and the entry from 1. The definitions are at the end of
[O12/Defs.lean](lean/O12/Defs.lean), in the namespace `O12.Witness`, and
[O12/Witness.lean](lean/O12/Witness.lean) proves their properties.

| | value |
|---|---|
| bath | `β_b = 1` |
| energies (`Witness.E`) | `E = (0, 1, 2, 64) · log 16` |
| Boltzmann weights at `β_b` | `w = (1, 1/16, 1/256, r)` with `r = 16⁻⁶⁴` |
| auxiliary vector | `g = (0, 1, 2/3, 8/15)`, with thermal mean `μ = ∑ wᵢgᵢ / ∑ wᵢ ≈ 0.0610501` |
| downward rates (`Witness.rate`; `a_ij` is from `j` to `i`) | `a₀₁ = 47/48 − μ − 112r/25 ≈ 0.91812`, `a₀₂ = 3/2 − 3μ/2 − 128r/25 ≈ 1.40842`, `a₀₃ = 31/20 − 15μ/8 ≈ 1.43553`, `a₁₂ = 1`, `a₁₃ = 3/5`, `a₂₃ = 1/10` |
| upward rates | `a_ji = a_ij w_j / w_i` (detailed balance) |

The Lean files prove the following. Numbers marked ≈ were computed separately and are not part of
the proof.

* **Triplets.** In each of the four triplets `(0,1,2)`, `(0,1,3)`, `(0,2,3)`, `(1,2,3)` both
  inequalities of Eq. (3) fail, so each triplet violates the conditions whichever branch applies
  (the ratio `k` of the paper is ≈ `2.469`, `2.087`, `1.086` and `0.659`). Computed in exact
  rational arithmetic, not in Lean, all eight margins (left side minus right side) are negative,
  the one closest to zero being ≈ `−0.025` (first inequality, triplet `(0,1,3)`), so the triplets
  also violate Eq. (3) if its inequalities are read as non-strict.
* **Spectrum.** The row vectors `1` and `f = g − μ` are left eigenvectors of `M`, with eigenvalues
  `0` and `−1`, and every other eigenvalue is below `−2` (they are ≈ `−2.1355` and `−2.4519`). So
  `λ₂ = −1` is simple, and in every mode expansion `b₂(β)` is a fixed nonzero multiple of
  `f · Π(β)`.
* **The effect.** With `x = 16^(−β)`, `f · Π(β) = G(x) − μ` for
  `G(x) = (x + 2x²/3 + 8x⁶⁴/15) / (1 + x + x² + x⁶⁴)`, and exactly
  `G(1) = 11/20 < G(1023/1024) < G(127/128)`. So `f · Π(β)` is ≈ `0.4889499` at `β = 0`,
  ≈ `0.4890371` at `β₁ = log(1024/1023) / log 16 ≈ 0.00035` and ≈ `0.4892979` at
  `β₂ = log(128/127) / log 16 ≈ 0.0028`; it is `0` at `β = β_b` and at most `1/8` in absolute value
  for `β ≥ β_b`. Hence the maximum of `|b₂|` over all `β ≥ 0` is attained strictly between `0` and
  `β_b`: numerically at `β ≈ 0.0027`, where `f · Π ≈ 0.4892987`, an initial temperature about 370
  times the bath's. `witnessFigures` proves that this maximum exceeds `|b₂|` at `β = 0` by a factor
  greater than 1.0007 and at most 1.0008, and that every point where it is attained lies at an
  initial temperature between 365 and 380 times the bath's.

The institute's preregistration (issue #17871) explains the mechanism: the top level is populated
only at very high temperature and carries a large slow-mode component (`8/15` against the mean
`μ ≈ 0.061`), and the triplet conditions, which see one triplet at a time, do not detect this.

## How the Lean definitions match the entry

The definitions of [Challenge.lean](lean/Challenge.lean) are those of
[O12/Defs.lean](lean/O12/Defs.lean), which the proofs use, copied without change. The definitions
of version 1:

| The entry | Lean | Remarks |
|---|---|---|
| an `N`-level system with energies `E₁ < ⋯ < E_N` | `E : Fin N → ℝ` with `StrictMono E`, and `hN : 3 ≤ N` | levels numbered from 0; three levels are needed to name `λ₁, λ₂, λ₃` |
| Pauli master equation `ṗ = M p` | `generator a`: `M i j = a i j` for `i ≠ j`, `M j j = -∑ l ∈ univ.erase j, a l j` | Eq. (1) of the paper; `a i j` is the rate from `j` to `i`. Version 1 uses only `M` and its eigenvectors; version 2 adds the time evolution (next table) |
| rates obeying detailed balance at `0 < β_b < ∞` | `DetailedBalance E βb a`: `a j i = a i j * Real.exp (-βb * (E j - E i))`, with `0 < βb` and `0 < a i j` for `i ≠ j` | the paper's convention |
| thermal state at `β_in` | `thermal E β i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)` | |
| `p(t) − π(β_b) = ∑_{k≥2} b_k(β_in) e^(λ_k t) v_k` with `0 > λ₂ > λ₃ ≥ ⋯` | `ModeExpansion hN E βb a`: a basis `V` of eigenvectors of `generator a` with eigenvalues `eig`, antitone, `eig 0 = 0`, `eig 1 < 0`, `eig 2 < eig 1`, and `thermal E β = thermal E βb + ∑ k ∈ univ.erase 0, b k β • V k` for every `β` | the entry's expansion at `t = 0` (Eq. (2) of the paper). Since `V` is a basis, it determines the coefficients `b k β` for `k ≠ 0` |
| `\|b₂\|` | `S.slowOverlap β = \|S.b 1 β\|` | index `1` is the second mode |
| a Markovian Mpemba effect: `\|b₂\|` has a maximum at some `β_in ≠ β_b` | `MpembaEffect`: a mode expansion `S` and a `β` with `0 < β`, `β ≠ βb` and `IsLocalMax S.slowOverlap β` | see the next section |
| `C_ijk`: the conditions of Eq. (3) applied to the rates among `{i, j, k}` | `TripletCondition E βb a m z p`, for the levels `− = m`, `0 = z`, `+ = p` with the original rates: `(1 ≤ k ∧ a₋₊ C₊₋ − a₀₊ C₊₀ > a₋₀ (1 − e^(−β_b Δ₀₋))) ∨ (k ≤ 1 ∧ a₋₊ e^(−β_b Δ₀₋) > a₀₊)` | `k` and `C_ij` as in the paper; `TripletConjecture` applies it to every `i < j < k` |
| if every triplet violates `C_ijk`, the system shows no Markovian Mpemba effect | `TripletConjecture` | |

The definitions of version 2, in the namespace `O12.DefsMore` (quotations from version 2 of the
paper unless another source is named):

| The paper or the entry | Lean | Remarks |
|---|---|---|
| "a secular Markovian Master equation for the state populations: `ṗ(t) = M p(t)`" | `flow a t p₀ = NormedSpace.exp (t • generator a) *ᵥ p₀`; `IsMasterSolution`, `MasterEquation` | `masterEquation` proves that `flow` is the solution, so the choice of Mathlib's exponential does not matter |
| `p(t) − π(β_b) = ∑_{k≥2} b_k(β_in) e^(λ_k t) v_k` (the entry) | `FlowModeExpansion` | assumes detailed balance, which makes `Π(β_b)` stationary; `ModeExpansion` alone does not say so |
| "`b₂` is the overlap of the initial state with the slowest mode. This mode determines the asymptotic dynamics" | `SlowestMode`: `e^(−λ₂ t) (p(t) − Π(β_b)) → b₂(β) V₂` | |
| "a system farther away in temperature from equilibrium thermalizes before one that is initially closer" (abstract) | `MpembaEffectDist D`: `0 < βfar`, `0 < βnear`, both on the same side of `βb`, `βfar` farther from it, and from some time on `D (p_far t) < D (p_near t)` | "farther" is in temperature; the definition does not ask the farther state to start farther in `D` (the witness's does in `L¹`, `counterexampleDist`) |
| the distance from equilibrium: the criterion "holds for any distance definition that always contracts with time, increases with initial temperature, and is continuous and convex" | `normDist ν` for a norm `ν` (a seminorm with `IsNorm ν`), `l1Dist`, and `relEntropy`, the relative entropy of Lu and Raz | the paper fixes no distance; see caveat 1 |
| `\|b₂\|` "has a maximum at some `β_in ≠ β_b`" (the entry), read as a global maximum | `MpembaEffectGlobalMax`: `\|b₂\|` at some `β > 0`, `β ≠ βb`, is at least its value at every `β' ≥ 0` | the strongest of the readings |
| "For `0>λ₂>λ₃`, and `b₂≠0`, ... the necessary condition for Mpemba is `db₂/dβ_in = 0` for `β_in ≠ β_b`" | `MpembaEffectStationary`: `b₂ ≠ 0` and `HasDerivAt b₂ 0` at some `β > 0`, `β ≠ βb` | `b₂ ≠ 0` is asked at that point; the weakest of the readings |
| "energy levels are also not nearly degenerate" | `δ ≤ βb * (E j - E i)` for `i < j`, in `TripletConjectureV2 δ` and its three variants; `δ * a k l < E j - E i` in `CounterexampleRateGap` | the paper does not quantify "nearly"; see caveat 4 |
## Modelling choices and caveats

1. **The effect.** As in the entry, `TripletConjecture` and `Counterexample` define the effect by
   the `|b₂|` criterion. Version 2 adds the time evolution `p(t) = exp(tM) p(0)` and proves that,
   for increasing energies, `β_b > 0`, detailed balance and a mode expansion, the criterion is
   equivalent to the effect defined through the distance of `p(t)` from equilibrium, for every norm
   and for the relative entropy (`criterionIffNorm`, `criterionIffRelEntropy`). The paper says that
   the criterion holds for any distance that contracts with time, increases with the initial
   temperature and is continuous and convex. The two theorems cover every norm, including norms
   without these properties, and the relative entropy; other distances of that kind, such as other
   f-divergences, are outside them.
2. **"Has a maximum" is read as a local maximum** (`IsLocalMax`, which is not strict) at some
   `β > 0` with `β ≠ β_b`, in some mode expansion. This is the weakest reading of "has a maximum":
   it makes the effect easiest to exhibit, and so the conjecture strongest and its refutation
   weakest. A plateau cannot satisfy it: for distinct energies, `noPlateau` proves that every local
   maximum of `|b₂|` is strict and has `b₂ ≠ 0` and `db₂/dβ = 0`, and `localMaxIffPair` that on each
   side of `β_b` there is one exactly when two initial states on that side have the strictly smaller
   `|b₂|` at the one farther from `β_b`. `Counterexample` also states this two-temperature form on
   the hot side (item 4 above). Version 2 also proves the stronger readings, a global maximum over
   all `β ≥ 0` (`counterexampleGlobalMax`) and a point with `b₂ ≠ 0` and `db₂/dβ = 0`, which is how
   version 2 of the paper states the criterion (`counterexampleStationary`), and refutes the
   conjecture under both. For the named witness the same facts are `Witness.global_max` and
   `Witness.stationary` in [O12/Main.lean](lean/O12/Main.lean).
3. **Choices that narrow the conjecture.** Only `β > 0` counts, the rates must be strictly
   positive, and under the `|b₂|` readings a system with `λ₂ = λ₃` has no mode expansion and so
   counts as showing no effect. Each of these makes the conjecture weaker, so refuting it is
   stronger. The distance readings (`TripletConjectureNorm`, `TripletConjectureRelEntropy` and their
   version-2 variants) do not involve a mode expansion, so they also cover systems with `λ₂ = λ₃`.
4. **Near degeneracy.** Version 2 of the paper assumes that no levels are nearly degenerate, without
   saying how near. `TripletConjecture` has no such hypothesis. `TripletConjectureV2 δ` and its
   three variants add the hypothesis that every gap is at least `δ` in units of `1/β_b`, and the
   four refutations hold for every `δ ≤ log 16 ≈ 2.77`, the smallest gap of the witness
   (`Witness.gap`). This is far above the minimal gap `E_{i+1} − E_i = 0.1` that the paper's
   sampling imposes "to avoid nearly degenerate systems" (Supporting Information). A larger `δ`
   makes the conjecture weaker; these theorems do not reach thresholds above `log 16`. The reason
   the paper gives for the assumption is the secular master equation, whose validity is a matter of
   gaps compared with rates; `counterexampleRateGap` gives, for every `δ`, a counterexample whose
   gaps all exceed `δ` times every rate.
5. **The witness is extreme.** The top level has Boltzmann weight `16⁻⁶⁴` at the bath temperature
   (its energy is `64 log 16 ≈ 177` in units of `1/β_b`, against `β_b E_i ≤ 5` in the paper's
   sampling), `|b₂|` rises only about 0.07% above its infinite-temperature value, and the maximum
   sits at an initial temperature about 370 times the bath's. `witnessFigures` proves both figures
   within bounds: the rise is more than 0.07% and at most 0.08%, and every maximizer lies at an
   initial temperature between 365 and 380 times the bath's. Whether counterexamples exist with
   moderate parameters, which the entry lists as open, and whether this one is physically
   realizable or robust, which the supplement of version 2 of the paper lists among the questions
   to ask of any counterexample, are outside the scope of this repository. The paper's
   zero-temperature theorem is not affected.
6. **The source of the counterexample is a pull request**, not a paper, and it has not been peer
   reviewed. This repository checks its mathematics in Lean; it is not an expert assessment.
7. **A compiler option next to six definitions.** In `O12/Defs.lean` and `Challenge.lean`,
   `set_option backward.proofsInPublic true in` precedes `ModeExpansion`,
   `ModeExpansion.slowOverlap` and, in version 2, `FlowModeExpansion`, `SlowestMode`,
   `MpembaEffectStationary` and `NoPlateau`. It keeps the `by omega` proofs of index bounds such as
   `0 < N`, `1 < N` and `2 < N` inside these declarations in the public scope, so that their
   auxiliary lemmas get the same names in both files, as Comparator requires. A proof inside a
   definition does not change what the definition means.
8. **Where the statements of version 2 are.** Their definitions are at the end of `O12/Defs.lean`,
   after those of version 1, with the same text and in the same order as in `Challenge.lean`;
   `O12/DefsMore.lean` only re-exports them. Lean names an auxiliary proof inside a definition, such
   as the proof behind a numeral, after the first definition of the same file that needs it, and
   Comparator compares these names; so the definitions must be elaborated in one file, in the same
   order, on both sides. `WitnessFigures` mentions the witness's energies `Witness.E` and rates
   `Witness.rate`, which version 1 defined in `O12/Witness.lean`, a module that imports
   `O12/Defs.lean` and so cannot be imported by it. A second statement module placed after
   `O12/Witness.lean` does not work: in the single file `Challenge.lean`, `Witness.E` would reuse
   the auxiliary proof of the numeral `16` made for an earlier definition, while in
   `O12/Witness.lean` it would get one of its own (`O12.Witness.E._proof_1`), and the two copies of
   the definition would not agree (a trial run showed this). So version 2 moves the ten definitions
   of the witness (`level`, `E`, `r`, `w`, `g`, `μ`, `a01`, `a02`, `a03`, `rate`), unchanged, from
   `O12/Witness.lean` to `O12/Defs.lean`, after the definitions of version 1 and before those of
   version 2; `O12/Witness.lean` keeps the theorems about them. The two theorems of version 1 do not
   mention these definitions.

## How the proof goes

### Version 1

* [O12/Defs.lean](lean/O12/Defs.lean): the statements, those of version 1 first, and the energies
  and rates of the witness.
* [O12/Modes.lean](lean/O12/Modes.lean): two general facts. The columns of a generator sum to zero.
  A real matrix with detailed balance (`M i j * w j = M j i * w i` with all `w i > 0`) has a real
  basis of eigenvectors with eigenvalues ordered from largest to smallest: scaling by `√w` gives a
  symmetric matrix, Mathlib's spectral theorem gives its eigenbasis, and a sorting permutation
  orders it.
* [O12/Witness.lean](lean/O12/Witness.lean): for the witness, the bounds `3/50 < μ < 1/16` and
  `r < 10⁻⁶`; positivity of the rates; detailed balance, from `e^(−(E_j − E_i)) = w_j / w_i`; for
  each triplet, both inequalities of Eq. (3) fail, by linear arithmetic from the bounds, so the
  branch on `k` does not matter (`not_condition`, `triplets`); the gaps (`gap`).
* [O12/Spectrum.lean](lean/O12/Spectrum.lean): `1ᵀM = 0` and `fᵀM = −fᵀ`, from the identity that
  defines `μ`. An eigenvector `v` with eigenvalue `l` therefore satisfies `l (1 · v) = 0` and
  `(l + 1)(f · v) = 0`. On the plane `1 · v = f · v = 0`, `v₀` and `v₁` are linear in `v₂` and
  `v₃`; substituting them into the eigenvalue equations of the last two coordinates, multiplied by
  `v₂` and `v₃` and added, gives `(l + A) v₂² + (l + B) v₃² = C v₂ v₃` for explicit `A`, `B`,
  `C`. If `l ≥ −2`, the left side is at least `(2/5) v₂² + (1/10) v₃²` and the
  right side at most `(v₂² + v₃²)/20`, so `v = 0` (`kernel`). Hence every eigenvalue is `0`, `−1`
  or below `−2` (`eigen_cases`), and `0` and `−1` are simple. With the eigenbasis of Modes, the
  ordered eigenvalues start `0, −1`, and the coordinates of `Π(β) − Π(β_b)` in that basis give a
  mode expansion (`nonempty_modeExpansion`). In any mode expansion, the second mode has eigenvalue
  `−1`, `f` vanishes on the later modes, and pairing the expansion with `f` gives
  `b₂(β) = f · Π(β) / (f · V₂)` (`b_eq`).
* [O12/Overlap.lean](lean/O12/Overlap.lean): the closed form `f · Π(β) = G(x) − μ`
  (`slow_thermal`); the exact comparisons `G(1) = 11/20 < G(1023/1024) < G(127/128)` by
  `norm_num`, which give the pair `β₁ < β₂` (`exists_pair`); `|f · Π(β)| ≤ 1/8` for `β ≥ β_b`
  (`abs_slow_le`). The continuous function `|f · Π|` has a maximum on `[0, 1]`. That maximum is at
  least the value at `β₂`, which exceeds the values at `β = 0` and `β = 1`, so it is attained
  strictly inside; and it exceeds `1/8`, so it also bounds `|f · Π|` for `β > 1` (`exists_max`).
* [O12/Main.lean](lean/O12/Main.lean): by `b_eq`, `|b₂| = c |f · Π|` with `c > 0`
  (`slowOverlap_eq`). This gives `global_max`, `local_max`, `hotter_smaller` and `stationary` for
  every mode expansion, and then `counterexample`. `tripletConjecture_false` applies the conjecture
  to the witness and contradicts the local maximum.

### Version 2

* [O12/DefsMore.lean](lean/O12/DefsMore.lean): re-exports the statements of version 2, which are at
  the end of O12/Defs.lean, for the modules below.
* [O12/MoreFlow.lean](lean/O12/MoreFlow.lean): Mathlib's derivative of the matrix exponential shows
  that `exp(tM) p₀` solves the master equation (an operator norm on matrices is opened inside this
  one proof only; it induces the usual topology). Solutions are unique by Gronwall's inequality
  (`ODE_solution_unique`), since `p ↦ M p` is Lipschitz. Detailed balance makes `Π(β_b)`
  stationary, so in a mode expansion `Π(β_b) + ∑ b_k e^(λ_k t) V_k` solves the equation with
  initial value `Π(β)` and is the time evolution. Since `λ_k < λ₂` for `k ≥ 3`,
  `e^(−λ₂ t) (p(t) − Π(β_b)) → b₂ V₂`.
* [O12/MorePlateau.lean](lean/O12/MorePlateau.lean): `b₂(β) = φ(Π(β)) − φ(Π(β_b))` for the
  coordinate functional `φ` of the second mode, a real-analytic function of `β`. The functions
  `e^(−βE_i)` with distinct `E_i` are linearly independent on every open interval (by induction:
  divide by one exponential and differentiate). If `b₂` were constant on an interval, `φ` would be
  a multiple of the total weight `1ᵀ`, which vanishes on `V₂` because `1ᵀM = 0` and `λ₂ ≠ 0`, while
  `φ(V₂) = 1`. Isolated zeros of analytic functions then make every local maximum of `|b₂|` strict,
  and the pair criterion follows (`noPlateau`, `localMaxIffPair`).
* [O12/MoreDistance.lean](lean/O12/MoreDistance.lean): from the limit of the slowest mode,
  `e^(−λ₂ t) ν(p(t) − Π(β_b)) → |b₂| ν(V₂)` for a norm `ν`, and
  `e^(−2λ₂ t) D(p(t) ‖ Π(β_b)) → |b₂|² ∑ᵢ V₂ᵢ² / (2 Π(β_b)ᵢ)` for the relative entropy, from
  `(1 + u) log(1 + u) − u = u²/2 + O(u³)`. Both limits increase strictly with `|b₂|`, so from some
  time on the state with the smaller `|b₂|` is the closer one. With MorePlateau this gives
  `criterionIffNorm` and `criterionIffRelEntropy`.
* [O12/MoreWitness.lean](lean/O12/MoreWitness.lean): for the witness, a point strictly between `0`
  and `1` where `|b₂|` attains its maximum over `β ≥ 0`, `b₂ ≠ 0` and `db₂/dβ = 0`
  (`max_stationary`, from `Witness.exists_max`); for `1/2 ≤ x ≤ 1` the `L¹` distance of a thermal
  state from equilibrium is `2 (Π₀(β_b) − Π₀(β))`, which orders the pair `x = 1023/1024`, `127/128`
  at the start (`l1_thermal`); then the counterexamples and refutations under the distance
  readings, the stronger readings and the conjecture of version 2 of the paper.
* [O12/MoreScale.lean](lean/O12/MoreScale.lean): multiplying every rate by one constant `c > 0`
  multiplies the generator by `c` and keeps detailed balance, Eq. (3) and the mode expansions (the
  same modes and `b_k`, the eigenvalues multiplied by `c`). Scaling the witness's rates down gives
  `counterexampleRateGap`.
* [O12/MoreBounds.lean](lean/O12/MoreBounds.lean) and
  [O12/MoreNumerics.lean](lean/O12/MoreNumerics.lean): upper bounds on `G` from tangent lines of
  `x⁶⁴` (Bernoulli's inequality) on pieces of `[0, 1]`, checked by `norm_num` at the ends of each
  piece: `G < 0.55039` on `[0, 1]`, and `G < 0.5503487701` outside `[0.992434, 0.992729]`, while
  `G(0.99257)` exceeds that value. With `0.550343 < G(127/128)`, `3/50 < μ < 1/16` and bounds on
  `−log(1 − y)`, these give `witnessFigures`.
* [O12/MainMore.lean](lean/O12/MainMore.lean): the twenty theorems, one per proposition.

## Files

| File | Content |
|---|---|
| [lean/Challenge.lean](lean/Challenge.lean) | the definitions of Defs and the 22 theorems, with `sorry` (606 lines, imports only Mathlib) |
| [lean/Solution.lean](lean/Solution.lean) | imports `O12.Main` and `O12.MainMore`, which prove the 22 theorems |
| [lean/O12/Defs.lean](lean/O12/Defs.lean) | the statements of versions 1 and 2, and the witness's energies and rates (489 lines) |
| [lean/O12/DefsMore.lean](lean/O12/DefsMore.lean) | re-exports the statements of version 2 (15 lines) |
| [lean/O12/Modes.lean](lean/O12/Modes.lean) | generators; ordered eigenbases under detailed balance (74 lines) |
| [lean/O12/Witness.lean](lean/O12/Witness.lean) | the witness: bounds, positive rates, detailed balance, triplets, gaps (158 lines) |
| [lean/O12/Spectrum.lean](lean/O12/Spectrum.lean) | left eigenvectors, the other eigenvalues, mode expansions, `b_eq` (306 lines) |
| [lean/O12/Overlap.lean](lean/O12/Overlap.lean) | the slow overlap in closed form, the pair and the maximum (149 lines) |
| [lean/O12/Main.lean](lean/O12/Main.lean) | the two theorems of version 1 and the extra theorems about the witness (117 lines) |
| [lean/O12/MoreFlow.lean](lean/O12/MoreFlow.lean) | the master equation, its solution and its mode expansion, the slowest mode (176 lines) |
| [lean/O12/MorePlateau.lean](lean/O12/MorePlateau.lean) | no plateau; local maxima and pairs of states (363 lines) |
| [lean/O12/MoreDistance.lean](lean/O12/MoreDistance.lean) | the `\|b₂\|` criterion and the effect for norms and the relative entropy (279 lines) |
| [lean/O12/MoreWitness.lean](lean/O12/MoreWitness.lean) | the witness under the further readings and the conjecture of version 2 of the paper (233 lines) |
| [lean/O12/MoreScale.lean](lean/O12/MoreScale.lean) | scaling all rates by one constant; the rate-relative reading (112 lines) |
| [lean/O12/MoreBounds.lean](lean/O12/MoreBounds.lean) | upper bounds on `G` by tangent lines of `x⁶⁴` (153 lines) |
| [lean/O12/MoreNumerics.lean](lean/O12/MoreNumerics.lean) | the figures quoted for the witness (101 lines) |
| [lean/O12/MainMore.lean](lean/O12/MainMore.lean) | the twenty theorems of version 2 (119 lines) |
| [lean/comparator.json](lean/comparator.json) | the Comparator configuration: the 22 theorems and the three permitted axioms |
| [lean/formalization.yaml](lean/formalization.yaml) | metadata: sources, authorship, AI use, scope, review |
| [lean/build.sh](lean/build.sh) | build without Lake, axiom check and kernel replay |
| [output/](output) | records of the checks run on version 2 ([build.txt](output/build.txt), [axioms.txt](output/axioms.txt), [replay.txt](output/replay.txt)) and on version 1 ([clean-check.txt](output/clean-check.txt)) |

## Build

With Lean 4.37.1 (via [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects it),
run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds every
module; Challenge.lean warns about its 22 deliberate `sorry`s. `lake comparator`, configured by
[lean/comparator.json](lean/comparator.json), checks that the 22 theorems of
[Challenge.lean](lean/Challenge.lean), which imports only Mathlib, are proved with the same
statements by Solution.lean, that the definitions they use agree on both sides, that the proofs use
no axiom other than `propext`, `Quot.sound` and `Classical.choice`, and that Lean's kernel accepts
them. Comparator sandboxes the build with bubblewrap (`bwrap`), which must be installed. Palomar
runs the comparison itself, with Lean's kernel and con-ron.

Without Lake, [lean/build.sh](lean/build.sh) compiles every module with plain `lean` against a
prebuilt Mathlib v4.37.1, with warnings counted as errors (except the 22 intended `sorry`s of
Challenge.lean). It then prints the axioms of the 22 theorems, fails if any axiom other than the
three standard ones appears, and replays every module in the kernel with `leanchecker`. Set `LEAN`
to a Lean 4.37.1 binary and `PKG` to a directory of built Lake packages; the default paths are those
of the author's build machine.

**What has been run on version 2.**

* Every module was compiled with Lean 4.37.1 in dependency order, with the flags of `build.sh`,
  through the campaign's compile wrapper, after the last change to the definitions.
* The fully elaborated forms (`set_option pp.all true`) of all 52 definitions (9 of version 1, the
  10 of the witness and 33 of version 2) were printed in the environment of Challenge.lean and in
  that of O12/Defs.lean, and were identical, the names of auxiliary proofs included. The types of
  the 27 auxiliary lemmas they use were identical in the environments of Challenge.lean,
  Solution.lean and O12/Defs.lean, and the statements of the 22 theorems were identical in
  Challenge.lean and Solution.lean. A script checked that the definitions of Challenge.lean are
  those of O12/Defs.lean byte for byte.
* After the last change to the `.lean` files, the campaign's clean-room script copied the sources
  to a new directory, compiled all 17 Lean files again with the same flags, printed the axioms of
  the 22 theorems (only `propext`, `Classical.choice` and `Quot.sound`) and replayed every module
  with `leanchecker` 4.37.1; all passed ([output/build.txt](output/build.txt),
  [output/axioms.txt](output/axioms.txt), [output/replay.txt](output/replay.txt)).
* Not yet run on this version: `build.sh` itself, `lake build` and `lake comparator`. Palomar's
  verification builds the project and runs Comparator on a pushed commit, and
  [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) starts that
  verification as an advisory preflight.

**What was run on version 1.** A separate audit built the six modules of version 1 with Lean 4.33.0
from a clean copy with warnings as errors, printed the axioms of both theorems (only the three
standard ones) and replayed every module with `leanchecker`; all passed. After the port to Lean
4.37.1, a separate verification agent made the same clean-room check
([output/clean-check.txt](output/clean-check.txt), run before two docstrings of version 1 were
reworded), and a local emulation of the comparison step of `lake comparator`, run on the compiled
modules, found the two theorems and every constant their statements use identical in
Challenge.lean and in the Solution environment. The strict build, the axiom report and the
clean-room check were run again on the final sources of version 1.

## Credits

* **The conjecture**, Eqs. (1)–(3) and the triplet construction: Ido Avitan, Roee Factor and David
  Gelbwaser-Klimovsky, "Necessary conditions for the Markovian Mpemba effect", arXiv:2603.04567
  (version 1 of 4 March 2026 and version 2 of 17 December 2026 state the same conjecture). The
  statements of version 2 of this repository follow version 2 of the paper: the master equation
  for the populations, the slowest mode, the stationary-point criterion and the assumption that
  the levels are not nearly degenerate.
* **The criterion** through the slowest-mode coefficient `b₂`: Zhiyue Lu and Oren Raz,
  "Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse", PNAS 114, 5083
  (2017), arXiv:1609.05271; also the relative entropy as a distance from equilibrium
  (`relEntropy`).
* **The counterexample**: The Omega Institute,
  [trureturing pull request #17892](https://github.com/the-omega-institute/trureturing/pull/17892)
  "Settle Avitan–Factor–Gelbwaser-Klimovsky 2026" (merged 16 October 2026), preregistered in
  [issue #17871](https://github.com/the-omega-institute/trureturing/issues/17871). The pull request
  credits the candidate and the counterexample family (the top level at `n log 16` for `n ≥ 42`, as
  issue #17871 states the family) to an automated search step of the institute's pipeline, a
  ChatGPT Pro task according to the issue, and the module design and the spectral certificate to
  the institute's orchestrating agent (Claude Code), which also made the exact checks of the
  witness. The issue fixes `n = 64` for the Lean witness. This repository takes from there the
  witness, the two inverse temperatures with `x = 1023/1024` and `127/128`, the bounds on `μ` and
  the plan of the certificate: the left eigenvectors `1` and `g − μ`, and the rest of the spectrum
  on the plane where both vanish. Compared with the proof outlined in the pull request, this proof
  bounds the eigenvalues on that plane by a quadratic-form estimate instead of the trace and
  determinant of the 2 × 2 block, proves that a mode expansion exists by the spectral theorem,
  states the effect for every mode expansion as in the entry, and proves that the maximum over all
  `β ≥ 0` lies strictly between `0` and `β_b`.
* **Related formalization**: the pull request adds a Lean file of its own,
  [MarkovMpembaTripletRefutation.lean](https://github.com/the-omega-institute/trureturing/blob/9905a19eda9c3b20647021fc1fa2cc2ac24bb856/D5/S3/StatisticalMechanics/MarkovMpembaTripletRefutation.lean).
  It was not used here, and the two Lean files were not compared; the description that follows
  rests on the pull request's own summary of its statement. According to the pull request, it
  states the effect as two initial temperatures on the same side of the bath temperature, of which
  the one farther from it has the smaller overlap with a simple slow left eigenvector: on the hot
  side the hotter one, on the cold side the colder one. Its hot-side case is close to item 4 of
  `Counterexample`.
* **The question as posed**: entry [O12](https://openquantumproblems.com/p/O12) of the Open Quantum
  Problems catalogue, which lists the pull request as a claimed solution and reports an exact
  recomputation of the counterexample.
* [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

## How this was made

Anthropic's Claude, running in Claude Code as a set of agents under the direction of the human
author named in [formalization.yaml](lean/formalization.yaml), wrote the Lean statements, the
proofs, this README and the metadata, on 24 and 25 December 2026.

Version 1 (24 December 2026). The statement was written first, from the catalogue entry and the
paper, and a separate agent reviewed it against the paper before the proofs were written; its
definitions and theorem statements were not changed afterwards. The proofs were written against
the fixed statement. A separate audit agent then rebuilt the package from a clean copy, checked the
axioms, replayed every module in Lean's kernel and compared the statement with the entry and the
paper. Two Claude models took part: `claude-opus-5-6` wrote the statement, a proof plan and the
proofs, and ran the review of the statement and the audit; `claude-opus-5-5` made the port to Lean
4.37.1 described next, wrote this README and the metadata, and ran the checks of the port.

The proof was first written for Lean 4.33.0 and then ported to Lean 4.37.1 and the module system.
The port changed the module headers, replaced in one proof a Mathlib lemma whose name has changed
(`Real.exp_nat_mul`, now `Real.exp_natCast_mul`), added the two `set_option` lines described above
with a comment, rewrapped long docstring lines, added or reworded credits in two module
docstrings, and corrected two docstrings that spoke of every pair of states where the theorems give
one pair. No definition or theorem statement changed.

Two further Claude Code agents then rehearsed Palomar's editorial review on the package. After
their reports, `claude-opus-5-5` revised this README and the metadata and reworded two docstrings:
that of `MpembaEffect`, identically in O12/Defs.lean and Challenge.lean, and a sentence of the
module docstring of Challenge.lean, both of which now say that the maximum is read as a local
maximum at some `β > 0`. No definition or theorem statement changed, and the build, the axiom
report and the kernel replay were run again on the final sources.

Version 2 (25 December 2026) used the model `claude-opus-5-5` throughout. One agent stated the
further results (the propositions in the namespace `O12.DefsMore`) and proved them in new modules,
without changing any definition or statement of version 1. Unlike the statement of version 1, these
statements were written by the agent that proved them. A separate agent then reviewed them against
version 2 of the paper, the catalogue entry, and the issue and pull request of The Omega Institute,
with compiled sanity checks, in two rounds. After the first round the proving agent added the gap
condition to the three counterexamples, the existence of a mode expansion to `CounterexampleDist`
and to `WitnessFigures`, the existence of a maximizer to `WitnessFigures`, the variants of the
conjecture of version 2 of the paper for the other readings, and the rate-relative reading
(`CounterexampleRateGap`); the second round found every statement faithful. A packaging agent then
moved the new definitions and those of the witness to the end of O12/Defs.lean (caveat 8), added the
theorems to Challenge.lean, Solution.lean and comparator.json, corrected the docstrings and the
parts of this README that the new results had made false, extended build.sh, ran the checks listed
under "What has been run on version 2" and updated the metadata.

The agents compiled only through wrapper scripts, and the rules of the work forbade `sorry`, added
axioms, `native_decide` and any change to a fixed statement. No human expert has reviewed the
statements, the proofs or these documents.

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and [formalization.yaml](lean/formalization.yaml),
which records the sources, the authorship and the AI use.

## License

[Apache License 2.0](LICENSE). The cited papers, the pull request and Mathlib keep their own
licences.
