module

public import PseudoRegular.WindowNear
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

-- Gaussian integral as in OneCut.Chi, kept local to avoid importing the tree model.
private theorem sq_mgf {t : ℝ} (ht : t < 1/2) : Integrable (fun x => exp (t*x^2)) (gaussianReal 0 1) ∧
    ∫ x, exp (t*x^2) ∂gaussianReal 0 1 = exp (-(1/2)*log (1-2*t)) := by
  have hp : 0 < 1-2*t := by linarith
  have e (x : ℝ) : gaussianPDFReal 0 1 x • exp (t*x^2) =
      (√(2*π))⁻¹*exp (-(1/2-t)*x^2) := by
    rw [gaussianPDFReal,smul_eq_mul,mul_assoc,← exp_add]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    ring_nf
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF,e]
    exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [e]
    rw [integral_const_mul,integral_gaussian,← sqrt_inv,← sqrt_mul (by positivity),
      sqrt_eq_rpow,rpow_def_of_pos (by have := pi_pos; positivity),
      show (2*π)⁻¹*(π/(1/2-t)) = (1-2*t)⁻¹ by have := pi_ne_zero; field_simp,log_inv]
    ring_nf

private theorem log_estimate {a b s : ℝ} (hb : 0 ≤ b) (ha : a ≤ b) (hs : 0 < s)
    (hst : 2*b*s < 1) :
    -(1/2)*log (1-2*(s*a)) - s*a ≤ s^2*a^2/(1-2*b*s) := by
  let d := 1-2*b*s
  have hd : 0 < d := sub_pos.mpr hst
  let F := fun t : ℝ => t^2*a^2/d + t*a + (1/2)*log (1-2*(t*a))
  let G := fun t : ℝ => 2*t*a^2*(1/d - 1/(1-2*(t*a)))
  have hh (t) (h : t ∈ Icc 0 s) : d ≤ 1-2*(t*a) := by
    have h1 := mul_le_mul_of_nonneg_left ha h.1
    have h2 := mul_le_mul_of_nonneg_right h.2 hb
    unfold d
    linarith
  have hf (t) (h : t ∈ Icc 0 s) : HasDerivAt F (G t) t := by
    have ht := hd.trans_le (hh t h)
    have hi := hasDerivAt_id' t
    have ha' := hi.mul_const a
    have hl := (((ha'.const_mul 2).const_sub 1).log ht.ne').const_mul (1/2)
    refine (((((hi.pow 2).mul_const (a^2)).div_const d).add ha').add hl).congr_deriv ?_
    unfold G
    norm_num
    generalize he : 1 - 2*(t*a) = v at ht ⊢
    field_simp
    rw [← he]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G hs
    (fun t h => (hf t h).continuousAt.continuousWithinAt)
    (fun t h => hf t (Ioo_subset_Icc_self h))
  have hpos : 0 ≤ G t := by
    refine mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg a)) (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le hd (hh t (Ioo_subset_Icc_self ht))
  rw [he,sub_zero,le_div_iff₀ hs,zero_mul] at hpos
  simp only [F,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,mul_zero,sub_zero,
    log_one,add_zero,d] at hpos
  linarith

/-- Sharp exponential moment upper bound for the centered diagonal Gaussian
form with signed coefficients. -/
theorem quad_diag_mgf {n : ℕ} (a : Fin n → ℝ) {b s : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i, |a i| ≤ b) (hs : 0 < s) (hst : 2*b*s < 1) :
    let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let f := fun g : Fin n → ℝ => Real.exp (s * ∑ i, a i * (g i ^ 2 - 1))
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤ Real.exp (s^2 * (∑ i, a i ^ 2) / (1 - 2*b*s)) := by
  let w := fun i (x : ℝ) => exp (s*a i*x^2)*exp (-(s*a i))
  have hi (i) : s*a i < 1/2 := by
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha i)) hs.le]
  have he (g : Fin n → ℝ) : exp (s * ∑ i, a i * (g i ^ 2 - 1)) = ∏ i, w i (g i) := by
    rw [Finset.mul_sum,exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold w
    rw [← exp_add]
    ring_nf
  dsimp only
  simp_rw [he]
  refine ⟨Integrable.fintype_prod (f := w) (fun i => (sq_mgf (hi i)).1.mul_const _),?_⟩
  rw [integral_fintype_prod_eq_prod w]
  simp_rw [w,integral_mul_const,(sq_mgf (hi _)).2,← exp_add,← exp_sum]
  rw [exp_le_exp,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => log_estimate hb ((le_abs_self _).trans (ha i)) hs hst

end OracleCount.PseudoRegular
