import FactorFour

/-! Axiom audit for oracle/entries/bin-number.md, Theorem 1. -/
open OracleCount.FactorFour

#print axioms average_best
#print axioms fitted_best
#print axioms BestCuts.smallest
#print axioms exists_fits
#print axioms coef_ne
#print axioms factor_four
#print axioms tilt_best
#print axioms tilt_factor_four

/-! Likelihood. The definitions, written out. -/
example (f g : ℝ → ℝ) : kl f g = ∫ x in (0:ℝ)..1, f x * Real.log (f x / g x) := rfl
example {n : ℕ} (X : Fin n → ℝ) (g : ℝ → ℝ) :
    logScore X g = -((∑ i, Real.log (g (X i))) / n) := rfl
example (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : mix n g x = (1 - 1/n) * g x + 1/n := rfl

#print axioms average_best_log
#print axioms fitted_best_log
#print axioms exists_log_fits
#print axioms log_coef_ne
#print axioms limits
#print axioms factor_four_log
#print axioms line_best
#print axioms line_factor_four_log
