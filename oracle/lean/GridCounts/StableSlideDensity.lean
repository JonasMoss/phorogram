module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Comparing translated Gaussian heights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The increase in variance absorbs a bounded discrepancy between means
after translation. Completing the square controls the density ratio
at every height, including the tails.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem slide_exponent {v w d : ℝ} (hv : 0 < v) (hw : v < w)
    (hm : d^2 ≤ 2*(w-v)) (x : ℝ) :
    -x^2/(2*v) ≤ 1 + -(x+d)^2/(2*w) := by
  have hw' := hv.trans hw
  field_simp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
  linarith only [sq_nonneg ((w-v)*x-v*d),mul_le_mul_of_nonneg_left hm (mul_pos hv hw').le]

variable {a b c : ℝ} {v w : ℝ≥0}

theorem slide_pdf (hv : 0 < v) (hw : v < w) (hvw : (w:ℝ) ≤ 4*v)
    (hm : (a+c-b)^2 ≤ 2*((w:ℝ)-v)) (x : ℝ) :
    gaussianPDFReal a v x ≤ 2*exp 1 * gaussianPDFReal b w (x+c) := by
  have hv' : 0 < (v:ℝ) := hv
  have hw' : 0 < (w:ℝ) := hv.trans hw
  have hnorm : (√(2*π*v))⁻¹ ≤ 2*(√(2*π*w))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hvw pi_pos.le]
  have he := exp_le_exp.mpr (slide_exponent hv' hw hm (x-a))
  rw [show x-a+(a+c-b) = x+c-b by ring,exp_add] at he
  unfold gaussianPDFReal
  exact (mul_le_mul hnorm he (exp_pos _).le (by positivity)).trans_eq (mul_mul_mul_comm ..)

theorem slide_density (hv : 0 < v) (hw : v < w) (hvw : (w:ℝ) ≤ 4*v)
    (hm : (a+c-b)^2 ≤ 2*((w:ℝ)-v)) {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal a v).real E ≤ 2*exp 1 * (gaussianReal b w).real {y | y-c ∈ E} := by
  have he : (gaussianReal b w).real {y | y-c ∈ E} = (gaussianReal (b-c) w).real E := by
    rw [← gaussianReal_map_sub_const,measureReal_def,measureReal_def,
      Measure.map_apply (by fun_prop) hE]
    rfl
  rw [he,measureReal_def,measureReal_def,gaussianReal_apply_eq_integral _ hv.ne',
    gaussianReal_apply_eq_integral _ (hv.trans hw).ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),← integral_const_mul]
  refine integral_mono (integrable_gaussianPDFReal _ _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn fun x => ?_
  simpa only [gaussianPDFReal_add] using slide_pdf hv hw hvw hm x

end OracleCount.GridCone
