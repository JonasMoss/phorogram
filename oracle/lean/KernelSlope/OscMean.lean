module
public import KernelSlope.OscMeanParts
import Mathlib.Tactic

/-! # Interior bound on the second derivative of the mean pilot

For oracle/notes/ratio-one-general.md, §1, (1.1). Unit kernel
mass controls the smoothed derivative of the density slope.
At distance s from either reflection point the kernel there is
bounded by 24/s, uniformly over bandwidths up to one.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b x t s : ℝ} {L : ℝ≥0}

theorem refKernel_distance (hb : 0 < b) (hb1 : b ≤ 1) (hs : 0 < s)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hxt : s ≤ |x-t|) :
    |refKernel b x t| ≤ 24/s := by
  have hsq := pow_le_pow_left₀ hs.le hxt 2
  rw [sq_abs] at hsq
  have hle : s/(2*b) ≤ Real.exp ((x-t)^2 / (4*b^2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith [sq_nonneg (s-b)]
  rw [abs_of_nonneg ((abs_nonneg _).trans (sineKernel_abs hb x t))]
  refine (refKernel_le hb hb1 hx ht).trans ?_
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hle).trans_eq (by
    field_simp
    norm_num)

theorem refKernel_average_deriv {v : ℝ → ℝ} (hl : LipschitzOnWith L v (Icc 0 1))
    (hb : 0 < b) (x : ℝ) :
    |∫ t in (0:ℝ)..1, deriv v t * refKernel b x t| ≤ L := by
  have ha : AbsolutelyContinuousOnInterval v 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L)
    rwa [uIcc_of_le zero_le_one]
  have hk := refKernel_cont_right hb x
  have hi := ha.intervalIntegrable_deriv.mul_continuousOn hk.continuousOn
  have hj := (hk.intervalIntegrable 0 1 (μ := volume)).const_mul (L:ℝ)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi.abs hj ?_).trans_eq ?_)
  · intro t ht
    have hK := (abs_nonneg _).trans (sineKernel_abs hb x t)
    rw [abs_mul,abs_of_nonneg hK,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hl) hK
  · rw [intervalIntegral.integral_const_mul,refKernel_mass hb,mul_one]

theorem mean_bend_bound {f : ℝ → ℝ} (h : H1Density f) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    {L : ℝ≥0} (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ x ∈ Icc s (1-s),
      ‖deriv (slopeSum (meanCoef f b)) x‖ ≤ A := by
  let v := derivWithin f (Icc 0 1)
  have hv := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have ha : AbsolutelyContinuousOnInterval v 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L)
    rwa [uIcc_of_le zero_le_one]
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨L + D*(24/s) + D*(24/s),by positivity,?_⟩
  intro b hb hb1 x hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hs.le.trans hx.1,hx.2.trans (sub_le_self _ hs.le)⟩
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hxt : s ≤ |x-t|) :
      |v t * refKernel b x t| ≤ D*(24/s) := by
    rw [abs_mul,← Real.norm_eq_abs]
    exact mul_le_mul (hD t ht) (refKernel_distance hb hb1 hs hx' ht hxt) (abs_nonneg _) hd
  rw [Real.norm_eq_abs,mean_bend_parts h hb x ha]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (refKernel_average_deriv hl hb x) (he 0 (left_mem_Icc.mpr zero_le_one) ?_)))
    (he 1 (right_mem_Icc.mpr zero_le_one) ?_))
  · simpa [abs_of_nonneg hx'.1] using hx.1
  · exact le_trans (by linarith [hx.2]) (neg_le_abs _)

end OracleCount.KernelSlope
