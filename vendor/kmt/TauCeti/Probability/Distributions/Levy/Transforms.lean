/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Levy/Transforms.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {c t : ℝ}

private theorem mgf_id_levyMeasure_zero_one (ht : t ≤ 0) :
    mgf id (levyMeasure 0 1) t = exp (-√(-2 * t)) := by
  rcases ht.lt_or_eq with ht | rfl
  · have hr : 0 < √(-2 * t) := sqrt_pos.2 (by linarith)
    have hμ : 0 < 1 / √(-2 * t) := by positivity
    have hcrit : 0 - 1 / (2 * (1 / √(-2 * t)) ^ 2) = t := by
      rw [div_pow, sq_sqrt (by linarith)]
      field_simp
      ring
    have hpoint (x : ℝ) : levyPDFReal 0 1 x * exp (t * x) =
        exp (-√(-2 * t)) * inverseGaussianPDFReal (1 / √(-2 * t)) 1 x := by
      have h := inverseGaussianPDFReal_mul_exp_eq_levyPDFReal_mul_exp (lam := 1) hμ 0 x
      rw [hcrit, zero_mul, exp_zero, mul_one, one_div_one_div] at h
      rw [h, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    rw [mgf, levyMeasure_eq_withDensity, funext (levyPDF_eq_ofReal 0 1),
      MeasureTheory.integral_withDensity_ofReal (measurable_levyPDFReal 0 1).aemeasurable
        (ae_of_all _ (levyPDFReal_nonneg 0 1))]
    simp only [id_eq, smul_eq_mul, hpoint, integral_const_mul,
      integral_inverseGaussianPDFReal hμ one_pos, mul_one]
  · let _ := isProbabilityMeasure_levyMeasure one_pos 0
    simp

/-- **The moment-generating function of a Lévy law** with location `m` and positive scale `c` is
`exp (m t - √(-2 c t))` on its exponential-integrability domain `t ≤ 0`. -/
theorem mgf_id_levyMeasure (hc : 0 < c) (m : ℝ) (ht : t ≤ 0) :
    mgf id (levyMeasure m c) t = exp (m * t - √(-2 * c * t)) := by
  rw [levyMeasure_eq_map_affine_levyMeasure_zero_one hc, mgf_id_map_affine,
    mgf_id_levyMeasure_zero_one (mul_nonpos_of_nonneg_of_nonpos hc.le ht), ← exp_add, mul_assoc,
    sub_eq_add_neg]

end TauCeti.Probability
