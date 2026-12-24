module
public import HaarRisk.Angular
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-! Joint Gaussian comparison for the two possible locations. -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive

def pairLoss (p : ℝ × ℝ) :=
  min (446631/400000) (min ((√5*p.1+p.2)^2/6) ((√5*p.1-p.2)^2/6))

theorem pair_bound (p) : |pairLoss p| ≤ 2 := by
  unfold pairLoss
  rw [abs_of_nonneg (by positivity)]
  exact (min_le_left _ _).trans (by norm_num)

private theorem squares (u v : ℝ) :
    min ((u+v)^2/6) ((u-v)^2/6) = (|u|-|v|)^2/6 := by
  have eq : (|u|-|v|)^2 = u^2 + v^2 - 2*|u*v| := by
    rw [abs_mul,sub_sq,sq_abs,sq_abs]; ring
  rw [eq]
  rcases le_total (u*v) 0 with h|h
  · rw [abs_of_nonpos h, min_eq_left (by nlinarith)]; ring
  · rw [abs_of_nonneg h, min_eq_right (by nlinarith)]; ring

private def integrand (p : ℝ × ℝ) :=
  p.1 * exp (-(p.1^2)/2) * pairLoss (p.1*cos p.2,p.1*sin p.2)

theorem polar_pair :
    (∫ p : ℝ × ℝ, exp (-(p.1^2+p.2^2)/2) * pairLoss p) =
    ∫ t in Ioo (-π) π, ∫ r in Ioi (0:ℝ), r * exp (-(r^2)/2) *
      min (446631/400000) (((√5 * |cos t| - |sin t|)^2 / 3)*r^2/2) := by
  have hi : Integrable integrand ((volume.restrict (Ioi (0:ℝ))).prod
      (volume.restrict (Ioo (-π) π))) := by
    have h := ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).restrict
      (s := Ioi 0)).comp_fst (volume.restrict (Ioo (-π) π))
    apply (h.norm.mul_const 2).mono' (by unfold integrand pairLoss; fun_prop)
    filter_upwards with p
    simp only [integrand,Real.norm_eq_abs,abs_mul,show -(p.1^2)/2 = -(1/2:ℝ)*p.1^2 by ring]
    exact mul_le_mul_of_nonneg_left (pair_bound _) (by positivity)
  rw [← integral_comp_polarCoord_symm, show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  trans ∫ p, integrand p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))
  · apply integral_congr_ae
    filter_upwards with p
    change p.1 * (exp (-((p.1*cos p.2)^2+(p.1*sin p.2)^2)/2) *
      pairLoss (p.1*cos p.2,p.1*sin p.2)) = _
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, ← mul_assoc]
    rfl
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  simp only [integrand,pairLoss,squares,abs_mul,abs_of_pos hr',abs_of_nonneg (sqrt_nonneg 5)]
  congr 2
  ring
end OracleCount.HaarRisk.Adaptive
