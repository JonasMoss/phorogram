module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (√(2*π))⁻¹) using 1
  · ext y; simp [gaussianPDFReal]
  · norm_num [Pi.neg_apply,Pi.pow_apply]; ring

private theorem pdf_integrable {f : ℝ → ℝ} (h : Integrable f (gaussianReal 0 1)) :
    Integrable (gaussianPDFReal 0 1 * f) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [Pi.mul_def] using h

/-- Integration by parts under the standard normal law. Integrability of
the three terms suffices, without separate boundary conditions at infinity. -/
theorem menu_stein {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1)) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hx : Integrable ((fun x => -x * gaussianPDFReal 0 1 x) * f) := by
    convert (pdf_integrable hxf).neg using 1
    ext x
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun x => -x * gaussianPDFReal 0 1 x) (v := f) (v' := f')
    (fun x _ => pdf_deriv x) (fun x _ => hd x) (pdf_integrable hf') hx (pdf_integrable hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [h, ← integral_neg]
  congr 1
  ext x
  ring

end OracleCount.PseudoRegular
