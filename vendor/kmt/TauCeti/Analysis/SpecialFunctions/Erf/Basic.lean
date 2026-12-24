/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Analysis/SpecialFunctions/Erf/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section

noncomputable section

open MeasureTheory Filter Set Real

open scoped Topology

namespace TauCeti

namespace Real

/-- The Gauss error function, `erf x = (2 / √π) * ∫ t in 0..x, exp (-t ^ 2)`. -/
def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2)

/-- The complementary error function, `erfc x = 1 - erf x`. -/
def erfc (x : ℝ) : ℝ := 1 - erf x

/-- The defining integral formula for the error function. -/
theorem erf_def (x : ℝ) : erf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) := (rfl)

/-- The defining formula for the complementary error function. -/
theorem erfc_def (x : ℝ) : erfc x = 1 - erf x := (rfl)

/-- The error function vanishes at the origin. -/
@[simp]
theorem erf_zero : erf 0 = 0 := by simp [erf_def]

/-- The error function is odd. -/
@[simp]
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h : (∫ t in (0 : ℝ)..x, rexp (-t ^ 2)) = ∫ t in (-x)..(0 : ℝ), rexp (-t ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      fun t : ℝ => rexp (-t ^ 2)
    simp only [neg_sq, neg_zero] at hcomp
    exact hcomp
  rw [erf_def, erf_def, h, intervalIntegral.integral_symm]
  ring

/-- The error function is strictly differentiable, with derivative `2 / √π * exp (-x ^ 2)`. -/
theorem hasStrictDerivAt_erf (x : ℝ) : HasStrictDerivAt erf (2 / √π * rexp (-x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ => rexp (-t ^ 2)).integral_hasStrictDerivAt 0 x).const_mul
    (2 / √π)

/-- The derivative of the error function. -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * rexp (-x ^ 2)) x :=
  (hasStrictDerivAt_erf x).hasDerivAt

/-- The error function is differentiable. -/
theorem differentiable_erf : Differentiable ℝ erf := fun x => (hasDerivAt_erf x).differentiableAt

/-- The error function is continuous. -/
@[fun_prop]
theorem continuous_erf : Continuous erf := differentiable_erf.continuous

/-- The Gaussian integral over the half-line, in the interval-integral form used by `erf`. -/
private theorem tendsto_intervalIntegral_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, rexp (-t ^ 2)) atTop (𝓝 (√π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := fun t : ℝ => rexp (-t ^ 2)) 0
      (by simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn) tendsto_id
  have hgauss : ∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rwa [hgauss] at h

/-- The error function tends to `1` at `+∞`. -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hπ : √π ≠ 0 := by positivity
  have h := tendsto_intervalIntegral_exp_neg_sq_atTop.const_mul (2 / √π)
  convert h.congr fun x => (erf_def x).symm using 2
  field_simp

/-- The error function tends to `-1` at `-∞`. -/
theorem tendsto_erf_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have h := (tendsto_erf_atTop.comp tendsto_neg_atBot_atTop).neg
  exact h.congr fun x => by simp [Function.comp_apply, erf_neg]

end Real

end TauCeti

namespace Real

open TauCeti.Real

/- The construction below follows Mathlib's `Real.tanOrderIso` and its totalized inverse
`Real.arctan`. -/

variable {x y : ℝ}

end Real
