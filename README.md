# O12 · The triplet conjecture for the Markovian Mpemba effect is false, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The development
has six modules and about 930 lines, with no added axiom, no `native_decide` and no `sorry` outside
the statement file [Challenge.lean](lean/Challenge.lean). Both main theorems depend only on
`propext`, `Classical.choice` and `Quot.sound` ([output/axioms.txt](output/axioms.txt)). The
counterexample is not new: The Omega Institute claimed it in October 2026 in a GitHub pull request,
with a Lean formalization of its own. This repository gives a separate Lean proof, stated in the
terms of entry [O12](https://openquantumproblems.com/p/O12) of the Open Quantum Problems catalogue,
and does not use the institute's Lean file.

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
necessary conditions for 3-level systems." On this basis the paper excludes the effect in
`N`-level systems whose downward rates are all equal, and for bosonic baths with sub-Ohmic, Ohmic
and super-Ohmic (`s ≤ 2`) spectra; its abstract states that "the conjecture rules out the effect
for sub-Ohmic and Ohmic bath spectra for bosonic baths". The counterexample shows that the
three-level test is not valid in general: already for four levels, a system can show the effect
although every triplet violates Eq. (3). It does not show that any of those systems exhibits the
effect; their exclusion for `N` levels loses its general justification but is not refuted. The supplement of the paper anticipates that counterexamples may be found and asks
that they be characterized (how common they are, their parameter range, whether they are physically
realizable and robust) to decide whether the conjecture remains useful; this repository treats
only the one example (caveat 5 below). According to issue #17871 of The Omega Institute, a later
paper of Gelbwaser-Klimovsky (arXiv:2609.09988v1, §II) already states the triplet reduction as
shown; that paper was not read for this repository.

The result concerns researchers on anomalous relaxation and the Mpemba effect in Markov jump
processes and open quantum systems: the line of work of Lu and Raz (2017) and of Klich, Raz,
Hirschberg and Vucelja ("Mpemba index and anomalous relaxation", Physical Review X 9, 021060
(2019)), reviewed by Teza, Bechhoefer, Lasanta, Raz and Vucelja ("Speedups in nonequilibrium
thermal relaxation: Mpemba and related effects", Physics Reports 1164, 1 (2026)); the paper cites
both. Whether counterexamples exist with moderate parameters remains open.

## The result

The two theorems compared by Comparator ([lean/comparator.json](lean/comparator.json)) are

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

## The counterexample

The proof uses the four-level system of The Omega Institute's pull request. In Lean the levels are
numbered from 0, in the paper and the entry from 1. The definitions are in
[O12/Witness.lean](lean/O12/Witness.lean).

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
  times the bath's.

The institute's preregistration (issue #17871) explains the mechanism: the top level is populated
only at very high temperature and carries a large slow-mode component (`8/15` against the mean
`μ ≈ 0.061`), and the triplet conditions, which see one triplet at a time, do not detect this.

## How the Lean definitions match the entry

The definitions of [Challenge.lean](lean/Challenge.lean) are those of
[O12/Defs.lean](lean/O12/Defs.lean), which the proof uses, copied without change.

| The entry | Lean | Remarks |
|---|---|---|
| an `N`-level system with energies `E₁ < ⋯ < E_N` | `E : Fin N → ℝ` with `StrictMono E`, and `hN : 3 ≤ N` | levels numbered from 0; three levels are needed to name `λ₁, λ₂, λ₃` |
| Pauli master equation `ṗ = M p` | `generator a`: `M i j = a i j` for `i ≠ j`, `M j j = -∑ l ∈ univ.erase j, a l j` | Eq. (1) of the paper; `a i j` is the rate from `j` to `i`. Only `M` and its eigenvectors enter, not the time evolution |
| rates obeying detailed balance at `0 < β_b < ∞` | `DetailedBalance E βb a`: `a j i = a i j * Real.exp (-βb * (E j - E i))`, with `0 < βb` and `0 < a i j` for `i ≠ j` | the paper's convention |
| thermal state at `β_in` | `thermal E β i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)` | |
| `p(t) − π(β_b) = ∑_{k≥2} b_k(β_in) e^(λ_k t) v_k` with `0 > λ₂ > λ₃ ≥ ⋯` | `ModeExpansion hN E βb a`: a basis `V` of eigenvectors of `generator a` with eigenvalues `eig`, antitone, `eig 0 = 0`, `eig 1 < 0`, `eig 2 < eig 1`, and `thermal E β = thermal E βb + ∑ k ∈ univ.erase 0, b k β • V k` for every `β` | the entry's expansion at `t = 0` (Eq. (2) of the paper). Since `V` is a basis, it determines the coefficients `b k β` for `k ≠ 0` |
| `\|b₂\|` | `S.slowOverlap β = \|S.b 1 β\|` | index `1` is the second mode |
| a Markovian Mpemba effect: `\|b₂\|` has a maximum at some `β_in ≠ β_b` | `MpembaEffect`: a mode expansion `S` and a `β` with `0 < β`, `β ≠ βb` and `IsLocalMax S.slowOverlap β` | see the next section |
| `C_ijk`: the conditions of Eq. (3) applied to the rates among `{i, j, k}` | `TripletCondition E βb a m z p`, for the levels `− = m`, `0 = z`, `+ = p` with the original rates: `(1 ≤ k ∧ a₋₊ C₊₋ − a₀₊ C₊₀ > a₋₀ (1 − e^(−β_b Δ₀₋))) ∨ (k ≤ 1 ∧ a₋₊ e^(−β_b Δ₀₋) > a₀₊)` | `k` and `C_ij` as in the paper; `TripletConjecture` applies it to every `i < j < k` |
| if every triplet violates `C_ijk`, the system shows no Markovian Mpemba effect | `TripletConjecture` | |

## Modelling choices and caveats

1. **The effect is defined by the `|b₂|` criterion**, as in the entry. The time evolution `p(t)` is
   not formalized.
2. **"Has a maximum" is read as a local maximum** (`IsLocalMax`, which is not strict) at some
   `β > 0` with `β ≠ β_b`, in some mode expansion. This is the weakest reading of "has a maximum":
   it makes the effect easiest to exhibit, and so the conjecture strongest and its refutation
   weakest. A plateau cannot satisfy it, by an argument that is not formalized: under the
   hypotheses of `TripletConjecture`, in a mode expansion, `b₂(β) = ℓ · Π(β)` for a nonzero left
   eigenvector `ℓ` of `λ₂`, a real-analytic function of `β` that vanishes at `β_b` and is not
   identically zero, because the functions `e^(−βE_i)` with distinct `E_i` are linearly
   independent. Hence a local maximum of `|b₂|` is
   strict and has `b₂ ≠ 0` and `db₂/dβ = 0`, and on each side of `β_b` there is one exactly when
   two initial states on that side have the strictly smaller `|b₂|` at the one farther from `β_b`.
   `Counterexample` also states this two-temperature form on the hot side (item 4 above), and for
   the witness the package proves stronger readings: `Witness.global_max` (the maximum of `|b₂|`
   over all `β ≥ 0` is attained strictly between `0` and `β_b`) and `Witness.stationary` (`b₂` is
   nonzero and has derivative zero at a point strictly between `0` and `β_b`, which is how version 2
   of the paper states the criterion). These two theorems are in [O12/Main.lean](lean/O12/Main.lean)
   and are not compared by Comparator.
3. **Choices that narrow the conjecture.** Only `β > 0` counts, the rates must be strictly
   positive, and a system with `λ₂ = λ₃` has no mode expansion and so counts as showing no effect.
   Each of these makes `TripletConjecture` weaker, so refuting it is stronger.
4. **Near degeneracy.** Version 2 of the paper assumes that no levels are nearly degenerate.
   `TripletConjecture` has no such hypothesis, but all gaps of the witness are at least
   `log 16 ≈ 2.77` in units of `1/β_b` (`Witness.gap`, a theorem about the named witness in
   [O12/Witness.lean](lean/O12/Witness.lean) that Comparator does not compare), far above the
   minimal gap `E_{i+1} − E_i = 0.1` that the paper's sampling imposes "to avoid nearly degenerate
   systems" (Supporting Information).
5. **The witness is extreme.** The top level has Boltzmann weight `16⁻⁶⁴` at the bath temperature
   (its energy is `64 log 16 ≈ 177` in units of `1/β_b`, against `β_b E_i ≤ 5` in the paper's
   sampling), `|b₂|` rises only about 0.07% above its infinite-temperature value, and the maximum
   sits at an initial temperature about 370 times the bath's. These figures are numerical, not
   theorems. The result says nothing about counterexamples with moderate parameters, which the
   entry lists as open, nor about whether this one is physically realizable or robust, which the
   supplement of version 2 of the paper lists among the questions to ask of any counterexample.
   The paper's zero-temperature theorem is not affected.
6. **The source of the counterexample is a pull request**, not a paper, and it has not been peer
   reviewed. This repository checks its mathematics in Lean; it is not an expert assessment.
7. **A compiler option next to two definitions.** In `O12/Defs.lean` and `Challenge.lean`,
   `set_option backward.proofsInPublic true in` precedes `ModeExpansion` and
   `ModeExpansion.slowOverlap`. It keeps the `by omega` proofs of the index bounds `0 < N`,
   `1 < N` and `2 < N` inside these two declarations in the public scope, so that their auxiliary
   lemmas get the same names in both files, as Comparator requires. A proof inside a definition does
   not change what the definition means.

## How the proof goes

* [O12/Defs.lean](lean/O12/Defs.lean): the statement.
* [O12/Modes.lean](lean/O12/Modes.lean): two general facts. The columns of a generator sum to zero.
  A real matrix with detailed balance (`M i j * w j = M j i * w i` with all `w i > 0`) has a real
  basis of eigenvectors with eigenvalues ordered from largest to smallest: scaling by `√w` gives a
  symmetric matrix, Mathlib's spectral theorem gives its eigenbasis, and a sorting permutation
  orders it.
* [O12/Witness.lean](lean/O12/Witness.lean): the witness and the bounds `3/50 < μ < 1/16` and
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

## Files

| File | Content |
|---|---|
| [lean/Challenge.lean](lean/Challenge.lean) | the definitions of Defs and the two theorems, with `sorry` (119 lines, imports only Mathlib) |
| [lean/Solution.lean](lean/Solution.lean) | imports `O12.Main`, which proves both theorems |
| [lean/O12/Defs.lean](lean/O12/Defs.lean) | the statement |
| [lean/O12/Modes.lean](lean/O12/Modes.lean) | generators; ordered eigenbases under detailed balance |
| [lean/O12/Witness.lean](lean/O12/Witness.lean) | the witness: energies, rates, detailed balance, triplets |
| [lean/O12/Spectrum.lean](lean/O12/Spectrum.lean) | left eigenvectors, the other eigenvalues, mode expansions, `b_eq` |
| [lean/O12/Overlap.lean](lean/O12/Overlap.lean) | the slow overlap in closed form, the pair and the maximum |
| [lean/O12/Main.lean](lean/O12/Main.lean) | the final theorems and the extra theorems about the witness |
| [lean/comparator.json](lean/comparator.json) | the Comparator configuration: the two theorems and the three permitted axioms |
| [lean/formalization.yaml](lean/formalization.yaml) | metadata: sources, authorship, AI use, scope, review |
| [lean/build.sh](lean/build.sh) | build without Lake, axiom check and kernel replay |
| [output/](output) | records of the checks run on this version |

## Build

With Lean 4.37.1 (via [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects it),
run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds every
module; Challenge.lean warns about its two deliberate `sorry`s. `lake comparator`, configured by
[lean/comparator.json](lean/comparator.json), checks that the two theorems of
[Challenge.lean](lean/Challenge.lean), which imports only Mathlib, are proved with the same
statements by Solution.lean, using no axiom other than `propext`, `Quot.sound` and
`Classical.choice`, and that Lean's kernel accepts the proofs. Comparator sandboxes the build with
bubblewrap (`bwrap`), which must be installed. Palomar runs the comparison itself, with Lean's
kernel and con-ron.

Without Lake, [lean/build.sh](lean/build.sh) compiles every module with plain `lean` against a
prebuilt Mathlib v4.37.1, with warnings counted as errors (except the two intended `sorry`s of
Challenge.lean). It then prints the axioms of the two theorems, fails if any axiom other than the
three standard ones appears, and replays every module in the kernel with `leanchecker`. Set `LEAN`
to a Lean 4.37.1 binary and `PKG` to a directory of built Lake packages; the default paths are those
of the author's build machine.

**What has been run.**

* Lean 4.33.0, before the port: a separate audit built the six modules from a clean copy with
  warnings as errors, printed the axioms of both theorems (only the three standard ones) and
  replayed every module with `leanchecker`. All passed.
* Lean 4.37.1, this version: the strict build of every module and the axiom report, recorded in
  [output/build.txt](output/build.txt) and [output/axioms.txt](output/axioms.txt), run after the
  last change to the `.lean` files. The runs used the flags of `build.sh`, through the campaign's
  compile wrapper. The campaign's clean-room script then copied the sources to a new directory,
  compiled all eight Lean files again with the same flags, printed the axioms of both theorems and
  replayed every module with `leanchecker` 4.37.1; all passed
  ([output/replay.txt](output/replay.txt)).
* Lean 4.37.1, before that last change, which reworded two docstrings: a separate verification
  agent made the same clean-room check, with the same result
  ([output/clean-check.txt](output/clean-check.txt)), and a local emulation of the comparison step
  of `lake comparator`, run on the compiled modules, found the two theorems and every constant
  their statements use identical in Challenge.lean and in the Solution environment. Docstrings are
  stored apart from the declarations that Comparator compares. The emulation is not part of this
  repository and does not replace the tool.
* Not yet run on this version: `build.sh` itself, `lake build` and `lake comparator`. Palomar's
  verification builds the project and runs Comparator on a pushed commit, and
  [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) starts that
  verification as an advisory preflight.

## Credits

* **The conjecture**, Eqs. (1)–(3) and the triplet construction: Ido Avitan, Roee Factor and David
  Gelbwaser-Klimovsky, "Necessary conditions for the Markovian Mpemba effect", arXiv:2603.04567
  (version 1 of 4 March 2026 and version 2 of 17 December 2026 state the same conjecture).
* **The criterion** through the slowest-mode coefficient `b₂`: Zhiyue Lu and Oren Raz,
  "Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse", PNAS 114, 5083
  (2017), arXiv:1609.05271.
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
author named in [formalization.yaml](lean/formalization.yaml), wrote the Lean statement, the
proofs, this README and the metadata. The statement was written first, from the catalogue entry
and the paper, and a separate agent reviewed it against the paper before the proofs were written;
its definitions and theorem statements were not changed afterwards. The proofs were written against
the fixed statement. A separate audit agent then rebuilt the package from a clean copy, checked the
axioms, replayed every module in Lean's kernel and compared the statement with the entry and the
paper. Two Claude models took part: `claude-opus-5-6` wrote the statement, a proof plan and the
proofs, and ran the review of the statement and the audit; `claude-opus-5-5` made the port to Lean
4.37.1 described next, wrote this README and the metadata, and ran the checks of the port. No human
expert has reviewed the statement, the proofs or these documents.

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

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and [formalization.yaml](lean/formalization.yaml),
which records the sources, the authorship and the AI use.

## License

[Apache License 2.0](LICENSE). The cited papers, the pull request and Mathlib keep their own
licences.
