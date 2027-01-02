module
public import KernelPilot.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The increasing segment of the Gaussian slope score

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The segment from
x + b/4 to x + b/2 maps onto a fixed nondegenerate interval for all
locations and positive bandwidths.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def gaussianCurve (b x t : ℝ) : ℝ := -((x-t)/b) * gaussKernel 1 ((x-t)/b)

theorem gaussian_curve_deriv (b x t : ℝ) :
    HasDerivAt (gaussianCurve b x)
      ((1-((x-t)/b)^2) * gaussKernel 1 ((x-t)/b) / b) t := by
  have h : HasDerivAt (fun y : ℝ => (x-y)/b) ((-1)/b) t :=
    ((hasDerivAt_id' t).const_sub x).div_const b
  have hg := (((((h.div_const 1).pow 2).neg.div_const 2).exp).div_const (1 * √(2 * Real.pi)))
  exact (h.neg.mul hg).congr_deriv (by simp only [Pi.neg_apply,Pi.pow_apply,gaussKernel]; ring)

theorem gaussian_curve_bounds {b : ℝ} (hb : 0 < b) (x : ℝ) {t : ℝ}
    (ht : t ∈ Icc (x+b/4) (x+b/2)) :
    deriv (gaussianCurve b x) t ∈ Ioc (0:ℝ) (1/b) := by
  have h₁ : -(1:ℝ)/2 ≤ (x-t)/b := (le_div_iff₀ hb).mpr (by linarith [ht.2])
  have h₂ : (x-t)/b ≤ -(1:ℝ)/4 := (div_le_iff₀ hb).mpr (by linarith [ht.1])
  have hz : 0 < 1-((x-t)/b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hp : 0 < gaussKernel 1 ((x-t)/b) := by unfold gaussKernel; positivity
  have hu : gaussKernel 1 ((x-t)/b) ≤ 1 := by
    refine (gaussKernel_le zero_le_one _).trans ?_
    rw [one_mul,div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  rw [(gaussian_curve_deriv b x t).deriv]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hp.le (sub_le_self 1 (sq_nonneg _))).trans hu) hb.le⟩

theorem gaussian_curve_segment : ∃ p q : ℝ, p < q ∧ ∀ {b : ℝ}, 0 < b → ∀ x : ℝ,
    gaussianCurve b x (x+b/4) = p ∧ gaussianCurve b x (x+b/2) = q ∧
    ContinuousOn (deriv (gaussianCurve b x)) (Icc (x+b/4) (x+b/2)) ∧
    ∀ t ∈ Icc (x+b/4) (x+b/2), DifferentiableAt ℝ (gaussianCurve b x) t ∧
      deriv (gaussianCurve b x) t ∈ Icc 0 (1/b) := by
  have hmono : StrictMonoOn (gaussianCurve 1 0) (Icc (0+1/4) (0+1/2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (gaussian_curve_deriv 1 0 t).continuousAt.continuousWithinAt)
      (fun t ht => (gaussian_curve_bounds zero_lt_one 0 (interior_subset ht)).1)
  refine ⟨gaussianCurve 1 0 (0+1/4), gaussianCurve 1 0 (0+1/2),
    hmono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num), ?_⟩
  intro b hb x
  have he (r : ℝ) : gaussianCurve b x (x+b/r) = gaussianCurve 1 0 (0+1/r) := by
    unfold gaussianCurve
    rw [show (x-(x+b/r))/b = (0-(0+1/r))/1 by field_simp; ring]
  refine ⟨he 4,he 2,?_,?_⟩
  · rw [show deriv (gaussianCurve b x) = fun t =>
      (1-((x-t)/b)^2) * gaussKernel 1 ((x-t)/b) / b from
        funext fun t => (gaussian_curve_deriv b x t).deriv]
    have := gaussKernel_continuous 1
    fun_prop
  · exact fun t ht => ⟨(gaussian_curve_deriv b x t).differentiableAt,
      Ioc_subset_Icc_self (gaussian_curve_bounds hb x ht)⟩

end OracleCount.GridCone
