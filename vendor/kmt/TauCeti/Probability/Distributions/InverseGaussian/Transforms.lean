/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/InverseGaussian/Transforms.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {μ lam t : ℝ}

/-- Exponential reweighting of an inverse Gaussian density is a reweighted Lévy density:
`f_IG(x) e^{tx} = e^{lam / μ} f_Lévy(x) e^{(t - lam / (2 μ²)) x}`, where the Lévy law has location
`0` and scale `lam`. For `lam ≤ 0` both sides vanish. -/
theorem inverseGaussianPDFReal_mul_exp_eq_levyPDFReal_mul_exp
    (hμ : 0 < μ) (t x : ℝ) :
    inverseGaussianPDFReal μ lam x * exp (t * x) =
      exp (lam / μ) * (levyPDFReal 0 lam x *
        exp ((t - lam / (2 * μ ^ 2)) * x)) := by
  by_cases hlam : 0 < lam
  swap
  · simp [inverseGaussianPDFReal_of_not_pos (fun h ↦ hlam h.2),
      levyPDFReal_of_nonpos (not_lt.mp hlam)]
  by_cases hx : 0 < x
  · rw [inverseGaussianPDFReal_of_pos hμ hlam hx, levyPDFReal_of_lt hx,
      sub_zero]
    have hfactor : √(lam / (2 * π * x ^ 3)) =
        √(lam / (2 * π)) * x ^ (-(3 / 2 : ℝ)) := by
      have hthree : (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) := by norm_num
      rw [Real.rpow_neg hx.le, hthree, Real.rpow_natCast_mul hx.le, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
      congr 1
      ring
    rw [hfactor]
    have he : -(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x) + t * x =
        lam / μ + (-lam / (2 * x) + (t - lam / (2 * μ ^ 2)) * x) := by
      field_simp
      ring
    simp only [mul_assoc, ← exp_add]
    simp only [mul_assoc] at he
    rw [he, exp_add]
    ring
  · simp [inverseGaussianPDFReal_of_nonpos (not_lt.mp hx),
      levyPDFReal_of_le (not_lt.mp hx)]

end TauCeti.Probability
