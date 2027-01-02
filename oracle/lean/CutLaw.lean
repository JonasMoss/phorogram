module
public import CutLaw.Example

/-! # The limit law of the best histogram with a fixed number of bins

Any positive C¹ density whose best cuts are unique and well determined. The main theorems are
`OracleCount.FactorFour.CutLaw.square_law` for least squares and
`OracleCount.FactorFour.CutLaw.likelihood_law` for likelihood. Both follow from `general_law`,
which holds for every score with the expansion `Scores`. `half_law` verifies the least squares
hypotheses for the density 1/2 + x and two bins, with explicit constants. The note is
oracle/note/fixed-bin/README.md, section "The regular limit in Lean". -/
