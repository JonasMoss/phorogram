/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Gaussian/Cdf.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.PDF

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory

open scoped Topology NNReal

namespace TauCeti.Probability

/-- On an interval, the Gaussian density integrates to the difference of two error-function
values. Both sides vanish at zero variance; otherwise the affine change of variables
`t ↦ (t - m) / √(2 * v)` turns the integral into the one defining `TauCeti.Real.erf`. -/
theorem intervalIntegral_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (a b : ℝ) :
    (∫ t in a..b, gaussianPDFReal m v t) =
      (Real.erf ((b - m) / √(2 * (v : ℝ))) - Real.erf ((a - m) / √(2 * (v : ℝ)))) / 2 := by
  by_cases hv : v = 0
  · subst v
    simp
  set c : ℝ := √(2 * (v : ℝ)) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * (v : ℝ) := Real.sq_sqrt (by positivity)
  -- Rewrite the density as a scalar multiple of the standard Gaussian kernel.
  have hdens : ∀ t : ℝ,
      gaussianPDFReal m v t = (√(2 * π * (v : ℝ)))⁻¹ * rexp (-((t - m) / c) ^ 2) := fun t => by
    rw [gaussianPDFReal, div_pow, hc2, neg_div]
  simp only [hdens]
  rw [intervalIntegral.integral_const_mul]
  -- Change variables.
  have h1 : (∫ t in a..b, rexp (-((t - m) / c) ^ 2)) =
      ∫ y in (a - m)..(b - m), rexp (-(y / c) ^ 2) :=
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => rexp (-(y / c) ^ 2)) m
  have h2 : (∫ y in (a - m)..(b - m), rexp (-(y / c) ^ 2)) =
      c • ∫ s in ((a - m) / c)..((b - m) / c), rexp (-s ^ 2) :=
    intervalIntegral.integral_comp_div (f := fun s : ℝ => rexp (-s ^ 2)) hc.ne'
  have h3 : (∫ s in ((a - m) / c)..((b - m) / c), rexp (-s ^ 2)) =
      (∫ s in (0 : ℝ)..((b - m) / c), rexp (-s ^ 2)) -
        ∫ s in (0 : ℝ)..((a - m) / c), rexp (-s ^ 2) :=
    (intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun s : ℝ => rexp (-s ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => rexp (-s ^ 2)).intervalIntegrable _ _)).symm
  have herf : ∀ z : ℝ, (∫ s in (0 : ℝ)..z, rexp (-s ^ 2)) = √π / 2 * Real.erf z := fun z => by
    rw [Real.erf_def]; field_simp
  -- The remaining constant is `1 / 2`.
  have hcs : c * √π = √(2 * π * (v : ℝ)) := by
    rw [hcdef, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [h1, h2, h3, herf, herf, smul_eq_mul]
  rw [eq_div_iff (two_ne_zero), ← hcs]
  field_simp

/-- Over a left half-line, the Gaussian density integrates to
`(1 + erf ((x - m) / √(2 * v))) / 2`. -/
theorem integral_Iic_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (∫ t in Iic x, gaussianPDFReal m v t) = (1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2 := by
  have hc : 0 < √(2 * (v : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
    (f := gaussianPDFReal m v) x (integrable_gaussianPDFReal m v).integrableOn
    (a := id) tendsto_id
  have hy : Tendsto (fun y : ℝ => (y - m) / √(2 * (v : ℝ))) atBot atBot :=
    Tendsto.atBot_div_const hc <| by
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_right (f := fun y : ℝ => y) (l := atBot) (-m) tendsto_id
  have hlim' : Tendsto (fun y : ℝ => ∫ t in y..x, gaussianPDFReal m v t) atBot
      (𝓝 ((1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2)) := by
    have h := ((tendsto_const_nhds (x := Real.erf ((x - m) / √(2 * (v : ℝ)))) (f := atBot)).sub
      (Real.tendsto_erf_atBot.comp hy)).div_const 2
    convert h.congr fun y => (intervalIntegral_gaussianPDFReal m (v := v) y x).symm using 2
    ring
  exact tendsto_nhds_unique hlim hlim'

/-- The cumulative distribution function of a Gaussian law with nonzero variance. -/
theorem cdf_gaussianReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = (1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2 := by
  rw [cdf_eq_real, measureReal_gaussianReal_eq_setIntegral m hv]
  exact integral_Iic_gaussianPDFReal m hv x

/-- The cumulative distribution function of the standard Gaussian law. -/
theorem cdf_gaussianReal_zero_one (x : ℝ) :
    cdf (gaussianReal 0 1) x = (1 + Real.erf (x / √2)) / 2 := by
  simpa using cdf_gaussianReal_eq 0 one_ne_zero x

/-- The standard Gaussian cumulative distribution function is symmetric about zero:
`Φ (-x) = 1 - Φ x`. -/
theorem cdf_gaussianReal_zero_one_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  rw [cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one, neg_div, Real.erf_neg]
  ring

/-- A Gaussian law with nonzero variance has its mean as median: its cumulative distribution
function takes the value `1 / 2` at the mean. -/
@[simp]
theorem cdf_gaussianReal_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (gaussianReal m v) m = 1 / 2 := by
  simp [cdf_gaussianReal_eq m hv, Real.erf_zero]

/-- The cumulative distribution function of a Gaussian law with nonzero variance is strictly
increasing. -/
theorem strictMono_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal m v)) :=
  strictMono_cdf_of_eq_withDensity (by rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def])
    (measurable_gaussianPDFReal m v).aemeasurable fun t ↦ gaussianPDFReal_pos m v t hv

/-- The cumulative distribution function of a Gaussian law with nonzero variance has the Gaussian
density as its derivative. -/
theorem hasDerivAt_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal m v)) (gaussianPDFReal m v x) x :=
  hasDerivAt_cdf_of_eq_withDensity (by rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def])
    (measurable_gaussianPDFReal m v).aemeasurable (ae_of_all _ (gaussianPDFReal_nonneg m v))
    (by rw [gaussianPDFReal_def]; fun_prop)

/-- The upper tail of a Gaussian law with nonzero variance is half the complementary error
function. -/
theorem measureReal_Ioi_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ioi x) = Real.erfc ((x - m) / √(2 * (v : ℝ))) / 2 := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_gaussianReal_eq m hv x, Real.erfc_def]
  ring

end TauCeti.Probability
