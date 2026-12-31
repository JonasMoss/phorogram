import RmgGap.Main

/-! # Check of the comparison of the RMG penalty with the perfect correction -/

open OracleCount.RmgGap MeasureTheory
open OracleCount OracleCount.HistogramAIC.LikelihoodPilot OracleCount.HistogramAIC.LikelihoodPilot.Search OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

/-- The perfect correction is the mean of the total log likelihood of the best fit on the sample
minus n times its mean under the true density 1/2 + x. -/
example (n : ℕ) [NeZero n] (j : ℕ) : perfect n j =
    ∫ X, ((∑ i, Real.log ((fitAt n j X).bins.hist (X i))) -
      n * ∫ x, Real.log ((fitAt n j X).bins.hist x) ∂linearLaw) ∂iid n := perfect_raw j

example (n k : ℕ) : rmg n k = Real.log ((n - 1).choose (k - 1)) + ((k - 1 : ℕ) : ℝ) +
    Real.log k ^ (5/2 : ℝ) := rfl

/-- The scale of the count. -/
example (n : ℕ) : scale n = (n:ℝ)^(1/3:ℝ) / ((2/3:ℝ) * Real.log n)^(1/3:ℝ) := rfl

#check @rmg_exceeds
#check @rmg_ratio

#print axioms rmg_exceeds
#print axioms rmg_ratio
