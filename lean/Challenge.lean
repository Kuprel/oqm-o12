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

The definitions below are copied without change from `O12/Defs.lean`; this file adds the two
theorems. Each `sorry` marks a statement to be proved; it is not a proof. `Solution.lean` imports
`O12/Main.lean`, which proves both theorems from the same definitions.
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

end O12
