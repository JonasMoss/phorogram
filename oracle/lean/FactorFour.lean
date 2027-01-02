module
public import FactorFour.Example
public import FactorFour.LikeExample

/-! # The factor four for a fixed number of fitted bins

Any positive C¹ density with unique and well determined best cuts. Theorem 1 of
oracle/entries/bin-number.md is `OracleCount.FactorFour.factor_four` for least squares and
`OracleCount.FactorFour.factor_four_log` for likelihood. Both follow from `limits`, which holds
for every score with the expansion `Scores`. `tilt_factor_four` verifies the least squares
hypotheses for the densities 1 + a (2x-1), and `line_factor_four_log` the likelihood hypotheses
for 1/2 + x and two bins. -/
