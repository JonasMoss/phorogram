import LineCount.Examples
import Mathlib.Probability.Distributions.Exponential

/-! Audit of the half-line theorems for `HalfH1` and of the examples. Run with
`lake env lean oracle/lean/LineExamplesCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.HalfRisk OracleCount.LineCount
open scoped Topology ENNReal NNReal

-- The half-line, with the objects of HalfRisk
#print axioms half_law
#print axioms half_law_counts
-- The normal densities
#print axioms normal_h1
#print axioms normal_tame
#print axioms normal_count_law
#print axioms normal_threshold
-- The Cauchy density
#print axioms cauchy_h1
#print axioms cauchy_tame
#print axioms cauchy_count_law
#print axioms cauchy_threshold
-- The exponential densities
#print axioms exp_h1
#print axioms exp_tame
#print axioms exp_rate
#print axioms exp_limit
#print axioms exp_count_law
#print axioms exp_risk
#print axioms exp_threshold

/-! The laws are the usual ones. -/

example (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : tailLaw (gaussianPDFReal μ v) = gaussianReal μ v :=
  (gaussianReal_of_var_ne_zero μ hv).symm

example (l : ℝ) : halfLaw (expDensity l) = expMeasure l := by
  rw [halfLaw, ← withDensity_indicator measurableSet_Ici, expMeasure, gammaMeasure]
  refine congrArg _ (funext fun x => ?_)
  rcases le_or_gt 0 x with hx | hx
  · rw [indicator_of_mem (mem_Ici.mpr hx), gammaPDF, gammaPDFReal, ite_eq_left hx]
    simp [expDensity]
  · rw [indicator_of_notMem (notMem_Ici.mpr hx), gammaPDF, gammaPDFReal, ite_eq_right hx.not_ge]
    simp
