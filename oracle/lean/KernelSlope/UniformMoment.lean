module
public import KernelSlope.UniformMeanLocal
import Mathlib.Tactic

/-! # A first absolute moment for the reflected Gaussian kernel

For oracle/notes/ratio-one-general.md, §1. On each side of x the
Gaussian envelope times the distance to x is an exact derivative,
up to its sign. This also covers x at either endpoint.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem refKernel_first_moment {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, refKernel b x t * |x-t|) ≤ 48*b := by
  let E := fun t : ℝ => Real.exp (-(x-t)^2 / (4*b^2))
  let P := fun t => 24*b * E t
  let D := fun t => 12/b * E t * (x-t)
  have hd (t) : HasDerivAt P (D t) t := by
    have h := ((((hasDerivAt_id' t).const_sub x).pow 2).neg.div_const (4*b^2)).exp.const_mul
      (24*b)
    refine h.congr_deriv ?_
    unfold D E
    simp only [Pi.neg_apply,Pi.pow_apply]
    field_simp
    ring
  have hc : Continuous D := by unfold D E; fun_prop
  have hK : Continuous (fun t => refKernel b x t * |x-t|) :=
    (refKernel_cont_right hb x).mul (continuous_const.sub continuous_id').abs
  have hl : (∫ t in (0:ℝ)..x, refKernel b x t * |x-t|) ≤ P x - P 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hx.1 (hK.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun t ht => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_right (refKernel_le hb hb1 hx ⟨ht.1,ht.2.trans hx.2⟩)
      (sub_nonneg.mpr ht.2)
  have hr : (∫ t in x..1, refKernel b x t * |x-t|) ≤ -(P 1 - P x) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _),← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hx.2 (hK.intervalIntegrable _ _)
      (hc.neg.intervalIntegrable _ _) fun t ht => ?_
    have ht' := sub_nonpos.mpr ht.1
    unfold D
    rw [abs_of_nonpos ht',← mul_neg]
    exact mul_le_mul_of_nonneg_right (refKernel_le hb hb1 hx ⟨hx.1.trans ht.1,ht.2⟩)
      (neg_nonneg.mpr ht')
  have hx' : P x = 24*b := by simp [P,E]
  have hp (t : ℝ) : 0 ≤ P t := by unfold P E; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable 0 x) (hK.intervalIntegrable x 1)]
  linarith only [hl,hr,hx',hp 0,hp 1]

end OracleCount.KernelSlope
