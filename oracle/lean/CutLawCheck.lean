import CutLaw
import FactorFour

/-! Axiom audit for oracle/note/fixed-bin/README.md, section "The regular limit in Lean". -/
open OracleCount.FactorFour OracleCount.FactorFour.CutLaw

/-! The limit process and the two linear and quadratic forms, written out. -/
example {k : ℕ} (f : ℝ → ℝ) (s u coef : Fin (k+1) → ℝ) (D : (Fin (k+1) → ℝ) → ℝ) (p : Paths k) :
    path f s coef D p u = ∑ j, coef j * B (p j) (f (s j) * u j) - curve D s u := rfl
example {k : ℕ} (D : (Fin (k+1) → ℝ) → ℝ) (s u : Fin (k+1) → ℝ) :
    curve D s u = iteratedDeriv 2 (fun r : ℝ => D (s + r • u)) 0 / 2 := rfl
example {k : ℕ} (f : ℝ → ℝ) (s u : Fin (k+1) → ℝ) (i : Fin k) : slope f s u i =
    ((f (s i.succ) - height f s i) * u i.succ -
      (f (s i.castSucc) - height f s i) * u i.castSucc) / width s i := rfl

#print IsPeak
#print axioms limits_at
#print axioms factor_four
#print axioms factor_four_log
#print axioms slutsky
#print axioms place_law
#print axioms report_law
#print axioms mean_curve
#print axioms general_law
#print axioms square_law
#print axioms likelihood_law
#print axioms half_best
#print axioms half_law
