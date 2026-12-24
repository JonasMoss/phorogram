/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/InverseGaussian/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Affine

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped ENNReal

namespace TauCeti.Probability

variable {μ lam x : ℝ}

/-- The real-valued inverse Gaussian density with mean `μ` and shape `lam`, equal to
`√(lam / (2π x³)) * exp (-lam (x - μ)² / (2 μ² x))` on the positive half-line. It vanishes
for `x ≤ 0` and unless both parameters are positive. -/
def inverseGaussianPDFReal (μ lam x : ℝ) : ℝ :=
  if 0 < μ ∧ 0 < lam ∧ 0 < x then
    √(lam / (2 * π * x ^ 3)) * exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x))
  else 0

/-- At positive parameters and a positive point, the real inverse Gaussian density has its
classical formula. -/
@[simp]
theorem inverseGaussianPDFReal_of_pos (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    inverseGaussianPDFReal μ lam x =
      √(lam / (2 * π * x ^ 3)) * exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x)) := by
  rw [inverseGaussianPDFReal, ite_eq_left ⟨hμ, hlam, hx⟩]

/-- The real inverse Gaussian density vanishes on the nonpositive half-line. -/
@[simp]
theorem inverseGaussianPDFReal_of_nonpos (hx : x ≤ 0) (μ lam : ℝ) :
    inverseGaussianPDFReal μ lam x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2

/-- The real inverse Gaussian density vanishes unless both parameters are positive. -/
@[simp]
theorem inverseGaussianPDFReal_of_not_pos (h : ¬ (0 < μ ∧ 0 < lam)) (x : ℝ) :
    inverseGaussianPDFReal μ lam x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩

/-- The real inverse Gaussian density is nonnegative. -/
theorem inverseGaussianPDFReal_nonneg (μ lam x : ℝ) : 0 ≤ inverseGaussianPDFReal μ lam x := by
  unfold inverseGaussianPDFReal; positivity

/-- For `y > 0`, the Gaussian argument `√(lam / y) * (y / μ + c)` of the cdf, rewritten in
terms of `√y`. -/
private theorem sqrt_div_mul_eq (lam μ c : ℝ) {y : ℝ} (hy : 0 < y) :
    √(lam / y) * (y / μ + c) = √lam * (√y / μ + c / √y) := by
  rw [sqrt_div' lam hy.le]
  field_simp
  rw [sq_sqrt hy.le]

/-- The derivative of `y ↦ √(lam / y) * (y / μ + c)` on the positive half-line. -/
private theorem hasDerivAt_sqrt_div_mul (hlam : 0 < lam) (μ c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ √(lam / y) * (y / μ + c)) (√(lam / y) * (1 / μ - c / y) / 2) y := by
  have hpos : 0 < lam / y := div_pos hlam hy
  have hdiv : HasDerivAt (fun y ↦ lam / y) (-(lam / y ^ 2)) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hy.ne').const_mul lam
  have hsq := hdiv.sqrt hpos.ne'
  have hlin : HasDerivAt (fun y ↦ y / μ + c) (1 / μ) y := by
    simpa using ((hasDerivAt_id y).div_const μ).add_const c
  convert hsq.mul hlin using 1
  have hsq' : √(lam / y) ^ 2 = lam / y := sq_sqrt hpos.le
  field_simp
  rw [hsq']
  field_simp
  ring

/-- The closed-form inverse Gaussian cdf on the positive half-line. At `x ≤ 0` the expression is
meaningless; see `cdfFormulaExt`. -/
private def cdfFormula (μ lam x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (√(lam / x) * (x / μ - 1)) +
    exp (2 * lam / μ) * cdf (gaussianReal 0 1) (-(√(lam / x) * (x / μ + 1)))

/-- The square root in the inverse Gaussian density splits as a quotient: writing the radicand as a
quotient by the perfect square `(√(2 π) x) ^ 2`. -/
private theorem sqrt_div_two_pi_mul_pow_three_eq (hx : 0 < x) :
    √(lam / (2 * π * x ^ 3)) = √(lam / x) / (√(2 * π) * x) := by
  have hrad : lam / (2 * π * x ^ 3) = (lam / x) / (√(2 * π) * x) ^ 2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
  rw [hrad, sqrt_div' _ (sq_nonneg _), sqrt_sq (by positivity)]

/-- On the positive half-line, the closed-form cdf has the density as its derivative. The two
Gaussian arguments `w₁ = √(lam / x) (x / μ - 1)` and `w₂ = √(lam / x) (x / μ + 1)` satisfy
`w₂ ^ 2 - w₁ ^ 2 = 4 lam / μ`, so the factor `exp (2 lam / μ)` turns `φ(w₂)` into `φ(w₁)` and the
two chain-rule terms combine. -/
private theorem hasDerivAt_cdfFormula (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (cdfFormula μ lam) (inverseGaussianPDFReal μ lam x) x := by
  set r := √(lam / x) with hr_def
  have hr2 : r ^ 2 = lam / x := sq_sqrt (div_pos hlam hx).le
  have h1 := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp x
    (hasDerivAt_sqrt_div_mul hlam μ (-1) hx)
  have h2 := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp x
    (hasDerivAt_sqrt_div_mul hlam μ 1 hx).neg).const_mul (exp (2 * lam / μ))
  convert h1.add h2 using 1
  · funext y
    simp [cdfFormula, sub_eq_add_neg]
  set A := exp (-(r * (x / μ + -1)) ^ 2 / 2) with hA
  have hφ1 : gaussianPDFReal 0 1 (r * (x / μ + -1)) = (√(2 * π))⁻¹ * A := by
    simp [gaussianPDFReal, hA]
  have hφ2 : exp (2 * lam / μ) * gaussianPDFReal 0 1 (-(r * (x / μ + 1))) =
      (√(2 * π))⁻¹ * A := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hA]
    rw [mul_left_comm, ← exp_add]
    congr 2
    rw [neg_sq, mul_pow, mul_pow, hr2]
    field_simp
    ring
  have hS : √(lam / (2 * π * x ^ 3)) = r / (√(2 * π) * x) :=
    sqrt_div_two_pi_mul_pow_three_eq hx
  have hE : -(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x) = -(r * (x / μ + -1)) ^ 2 / 2 := by
    rw [mul_pow, hr2]
    field_simp
    ring
  rw [inverseGaussianPDFReal_of_pos hμ hlam hx, Pi.neg_apply, ← hr_def, hφ1,
    ← mul_assoc (exp _), hφ2, hS, hE, ← hA]
  field_simp
  ring

/-- The closed-form cdf tends to `0` at `0` from the right: both Gaussian arguments tend to
`-∞`. -/
private theorem tendsto_cdfFormula_nhdsGT_zero (hlam : 0 < lam) (μ : ℝ) :
    Tendsto (cdfFormula μ lam) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun y ↦ √(lam / y)) (𝓝[>] 0) atTop :=
    tendsto_sqrt_atTop.comp ((tendsto_inv_nhdsGT_zero.const_mul_atTop hlam).congr
      fun y ↦ (div_eq_mul_inv lam y).symm)
  have hlin (c : ℝ) : Tendsto (fun y ↦ y / μ + c) (𝓝[>] 0) (𝓝 c) := by
    have h : Tendsto (fun y : ℝ ↦ y / μ + c) (𝓝 0) (𝓝 (0 / μ + c)) :=
      ((continuous_id.div_const μ).add continuous_const).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hw₁ : Tendsto (fun y ↦ √(lam / y) * (y / μ - 1)) (𝓝[>] 0) atBot := by
    simpa only [sub_eq_add_neg] using hr.atTop_mul_neg (neg_one_lt_zero) (hlin (-1))
  have hw₂ : Tendsto (fun y ↦ -(√(lam / y) * (y / μ + 1))) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (hr.atTop_mul_pos one_pos (hlin 1))
  have h := ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hw₁).add
    (((tendsto_cdf_atBot (gaussianReal 0 1)).comp hw₂).const_mul (exp (2 * lam / μ)))
  rw [mul_zero, add_zero] at h
  exact h

/-- The closed-form cdf tends to `1` at infinity. -/
private theorem tendsto_cdfFormula_atTop (hμ : 0 < μ) (hlam : 0 < lam) :
    Tendsto (cdfFormula μ lam) atTop (𝓝 1) := by
  have hs : Tendsto (fun y ↦ √y) atTop atTop := tendsto_sqrt_atTop
  have hw₁ : Tendsto (fun y ↦ √(lam / y) * (y / μ - 1)) atTop atTop := by
    have h : Tendsto (fun y ↦ √lam * (√y / μ + -1 / √y)) atTop atTop :=
      ((hs.atTop_div_const hμ).atTop_add (tendsto_const_nhds.div_atTop hs)).const_mul_atTop
        (sqrt_pos.mpr hlam)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [sub_eq_add_neg, sqrt_div_mul_eq lam μ (-1) hy]
  have hw₂ : Tendsto (fun y ↦ -(√(lam / y) * (y / μ + 1))) atTop atBot := by
    refine tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono (fun y ↦ ?_) hw₁)
    nlinarith [sqrt_nonneg (lam / y)]
  have h := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp hw₁).add
    (((tendsto_cdf_atBot (gaussianReal 0 1)).comp hw₂).const_mul (exp (2 * lam / μ)))
  rw [mul_zero, add_zero] at h
  exact h

/-- The closed-form cdf extended by zero to the nonpositive half-line, an antiderivative of the
density on `(0, ∞)` that is right-continuous at `0`. -/
private def cdfFormulaExt (μ lam : ℝ) : ℝ → ℝ := (Ioi 0).indicator (cdfFormula μ lam)

private theorem cdfFormulaExt_zero (μ lam : ℝ) : cdfFormulaExt μ lam 0 = 0 :=
  indicator_of_notMem (by simp) _

private theorem continuousWithinAt_cdfFormulaExt (hlam : 0 < lam) (μ : ℝ) :
    ContinuousWithinAt (cdfFormulaExt μ lam) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, cdfFormulaExt_zero]
  exact (tendsto_cdfFormula_nhdsGT_zero hlam μ).congr'
    (eventuallyEq_nhdsWithin_of_eqOn eqOn_indicator).symm

private theorem hasDerivAt_cdfFormulaExt (hμ : 0 < μ) (hlam : 0 < lam) (hx : x ∈ Ioi 0) :
    HasDerivAt (cdfFormulaExt μ lam) (inverseGaussianPDFReal μ lam x) x :=
  (hasDerivAt_cdfFormula hμ hlam hx).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds hx) eqOn_indicator)

private theorem tendsto_cdfFormulaExt_atTop (hμ : 0 < μ) (hlam : 0 < lam) :
    Tendsto (cdfFormulaExt μ lam) atTop (𝓝 1) :=
  (tendsto_cdfFormula_atTop hμ hlam).congr'
    (eventuallyEq_of_mem (Ioi_mem_atTop 0) eqOn_indicator).symm

private theorem integral_Ioi_zero_inverseGaussianPDFReal (hμ : 0 < μ) (hlam : 0 < lam) :
    ∫ x in Ioi 0, inverseGaussianPDFReal μ lam x = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_cdfFormulaExt hlam μ)
    (fun _ ↦ hasDerivAt_cdfFormulaExt hμ hlam)
    (fun x _ ↦ inverseGaussianPDFReal_nonneg μ lam x) (tendsto_cdfFormulaExt_atTop hμ hlam),
    cdfFormulaExt_zero, sub_zero]

/-- **Normalization of the inverse Gaussian density.** At positive parameters the real density
integrates to one. -/
theorem integral_inverseGaussianPDFReal (hμ : 0 < μ) (hlam : 0 < lam) :
    ∫ x, inverseGaussianPDFReal μ lam x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    fun x hx ↦ inverseGaussianPDFReal_of_nonpos (not_lt.mp hx) μ lam]
  exact integral_Ioi_zero_inverseGaussianPDFReal hμ hlam

end TauCeti.Probability
