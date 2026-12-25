module

public import O12.Defs

/-!
# OQM O12: the statements of version 2

The statements of version 2 of this package are at the end of `O12/Defs.lean`, after those of
version 1 and in the same order as in `Challenge.lean`, so that Comparator sees identical
definitions: the energies `Witness.E` and rates `Witness.rate` of the four-level witness, and the
further statements in the namespace `O12.DefsMore` (`MasterEquation`, `CriterionIffNorm`,
`CounterexampleDist`, `NoPlateau`, `TripletConjectureV2False`, `CounterexampleRateGap`,
`WitnessFigures` and the others). This module only re-exports them for the proof modules of
version 2.
-/
