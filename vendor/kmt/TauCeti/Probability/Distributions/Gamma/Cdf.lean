/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Gamma/Cdf.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {a r x : ℝ}

/-- Below the origin the gamma density integrates to `0`. -/
private lemma setIntegral_gammaPDFReal_Iic_of_nonpos (a r : ℝ) (hx : x ≤ 0) :
    ∫ t in Iic x, gammaPDFReal a r t = 0 := by
  have h : ∀ t ∈ Iio x, gammaPDFReal a r t = 0 := by
    intro t ht
    rw [gammaPDFReal, ite_eq_right (not_le.mpr (ht.trans_le hx))]
  rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio h, integral_zero]

/-- Collecting the rate into the integration variable: on the positive half-line the gamma density
is `Γ(a)⁻¹ * r` times Euler's integrand evaluated at `r * t`. -/
private lemma gammaPDFReal_eq_comp_mul (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    gammaPDFReal a r t =
      (Real.Gamma a)⁻¹ * r * ((r * t) ^ (a - 1) * Real.exp (-(r * t))) := by
  have hrpow : r * r ^ (a - 1) = r ^ a := by
    have h := Real.rpow_add hr 1 (a - 1)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  rw [gammaPDFReal, ite_eq_left ht.le, Real.mul_rpow hr.le ht.le, ← hrpow]
  ring

/-- The cumulative distribution function of the gamma law with shape `a` and rate `r` is the
regularized lower incomplete gamma function evaluated at the rate-scaled point,
`P(a, r * x)`.

No sign hypothesis on `x` is needed: below the support both sides are `0`, which is exactly the
clamping convention built into `TauCeti.regularizedGamma`. -/
@[simp]
theorem cdf_gammaMeasure_eq (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    cdf (gammaMeasure a r) x = regularizedGamma a (r * x) := by
  have hr0 : r ≠ 0 := hr.ne'
  rw [cdf_gammaMeasure_eq_integral ha hr]
  rcases le_or_gt x 0 with hx | hx
  · rw [setIntegral_gammaPDFReal_Iic_of_nonpos a r hx,
      regularizedGamma_eq_zero_of_nonpos_right a (mul_nonpos_of_nonneg_of_nonpos hr.le hx)]
  have hint := integrable_gammaPDFReal ha hr
  have hsplit : ∫ t in Iic x, gammaPDFReal a r t = ∫ t in Ioc (0 : ℝ) x, gammaPDFReal a r t := by
    rw [← Iic_union_Ioc_eq_Iic hx.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hint.integrableOn hint.integrableOn,
      setIntegral_gammaPDFReal_Iic_of_nonpos a r le_rfl, zero_add]
  have hsubst : ∫ t in (0 : ℝ)..x, (r * t) ^ (a - 1) * Real.exp (-(r * t)) =
      r⁻¹ * ∫ u in (0 : ℝ)..r * x, u ^ (a - 1) * Real.exp (-u) := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (c := r)
      (fun u : ℝ => u ^ (a - 1) * Real.exp (-u)) hr0
    simpa only [mul_zero, smul_eq_mul] using h
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioc
      (fun t ht => gammaPDFReal_eq_comp_mul hr ht.1),
    ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const_mul, hsubst,
    ← lowerIncompleteGamma_eq_integral (by positivity), regularizedGamma_eq_div]
  field_simp

/-- The mass a gamma law assigns to a lower half-line, in measure form. -/
@[simp]
theorem measureReal_Iic_gammaMeasure (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaMeasure a r).real (Iic x) = regularizedGamma a (r * x) := by
  have hp : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [← cdf_eq_real]
  exact cdf_gammaMeasure_eq ha hr x

/-- The upper tail of a gamma law is `1 - P(a, r * x)`. -/
@[simp]
theorem measureReal_Ioi_gammaMeasure (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaMeasure a r).real (Ioi x) = 1 - regularizedGamma a (r * x) := by
  have hp : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_gammaMeasure_eq ha hr]

end TauCeti.Probability
