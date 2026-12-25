module

public import O12.Main
public import O12.MainMore

/-!
# Solution: the triplet reduction for the Markovian Mpemba effect fails (OQM O12)

The theorems `O12.counterexample` and `O12.tripletConjecture_false` of `Challenge.lean` are proved
in `O12/Main.lean`. The twenty theorems of version 2 of this package (`O12.masterEquation`,
`O12.criterionIffNorm`, `O12.counterexampleDist`, `O12.noPlateau`, `O12.tripletConjectureV2_false`,
`O12.counterexampleRateGap`, `O12.witnessFigures` and the others) are proved in
`O12/MainMore.lean`. Both use the definitions of `O12/Defs.lean` (re-exported for the proofs of
version 2 by `O12/DefsMore.lean`), which are those of `Challenge.lean`. Comparator checks that the
statements and the definitions they use agree on both sides, and that the proofs use no axioms
other than `propext`, `Quot.sound` and `Classical.choice`.
-/
