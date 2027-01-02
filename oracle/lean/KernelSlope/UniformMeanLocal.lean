module
public import KernelSlope.UniformMeanKernel
import Mathlib.Tactic

/-! # Localization of the signed kernel

For oracle/notes/ratio-one-general.md, §1. The sine kernel can
lose mass at the boundary, but its integral against v(t) − v(x)
vanishes uniformly even there.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b x t D E d : ℝ} {v : ℝ → ℝ}

theorem sineKernel_bound (hb : 0 < b) (x : ℝ) (hv : ContinuousOn v (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, |sineKernel b x t * v t| ≤ refKernel b x t * D + E) :
    |∫ t in (0:ℝ)..1, sineKernel b x t * v t| ≤ D + E := by
  have hk := refKernel_cont_right hb x
  have hi : IntervalIntegrable (fun t => |sineKernel b x t * v t|) volume 0 1 :=
    ((sineKernel_cont hb x).continuousOn.mul hv).abs.intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hi
      (((hk.mul continuous_const).add continuous_const).intervalIntegrable _ _) h).trans_eq ?_)
  erw [intervalIntegral.integral_add ((hk.mul continuous_const).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_mul_const,refKernel_mass hb,
    intervalIntegral.integral_const]
  simp

theorem sineKernel_contraction (hb : 0 < b) (x : ℝ) (hv : ContinuousOn v (Icc 0 1))
    (hD : ∀ t ∈ Icc (0:ℝ) 1, |v t| ≤ D) :
    |∫ t in (0:ℝ)..1, sineKernel b x t * v t| ≤ D := by
  refine (sineKernel_bound (D := D) (E := 0) hb x hv ?_).trans_eq (add_zero _)
  intro t ht
  rw [abs_mul,add_zero]
  exact mul_le_mul (sineKernel_abs hb x t) (hD t ht) (abs_nonneg _)
    ((abs_nonneg _).trans (sineKernel_abs hb x t))

theorem sineKernel_off (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hxt : d ≤ |x-t|) :
    |sineKernel b x t| ≤ 48*b/d^2 := by
  have hdiv : d^2 / (4*b^2) ≤ Real.exp ((x-t)^2 / (4*b^2)) := by
    have hsq := pow_le_pow_left₀ hd.le hxt 2
    rw [sq_abs] at hsq
    have he := Real.add_one_le_exp ((x-t)^2 / (4*b^2))
    exact (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 4*b^2)).trans (by linarith)
  refine (sineKernel_abs hb x t).trans ((refKernel_le hb hb1 hx ht).trans ?_)
  rw [neg_div,Real.exp_neg]
  rw [← one_div]
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by positivity : 0 < d^2 / (4*b^2)) hdiv) (by positivity : 0 ≤ 12/b)).trans_eq ?_
  field_simp
  ring

theorem sineKernel_local (hv : ContinuousOn v (Icc 0 1)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      |∫ t in (0:ℝ)..1, sineKernel b x t * (v t - v x)| ≤ ε := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  let M := max D 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : |v t| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hD t ht).trans (le_max_left _ _)
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < ε*d^2/(192*M) by positivity))] with b hb hb1 hb' x hx
  change 0 < b at hb
  change b < 1 at hb1
  change b < ε*d^2/(192*M) at hb'
  refine (sineKernel_bound (D := ε/2) (E := ε/2) hb x
    (hv.sub continuousOn_const) ?_).trans_eq (add_halves ε)
  intro t ht
  rw [abs_mul]
  have hK := (abs_nonneg _).trans (sineKernel_abs hb x t)
  rcases lt_or_ge |x-t| d with hnear|hfar
  · have hu := hclose x hx t ht (by rwa [Real.dist_eq])
    rw [Real.dist_eq,abs_sub_comm] at hu
    exact (mul_le_mul (sineKernel_abs hb x t) hu.le (abs_nonneg _) hK).trans
      (le_add_of_nonneg_right (half_pos he).le)
  · have hu : |v t-v x| ≤ 2*M := (abs_sub _ _).trans (by linarith [hm t ht,hm x hx])
    have hh : 48*b/d^2 * (2*M) ≤ ε/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [(lt_div_iff₀ (by positivity : 0 < 192*M)).mp hb']
    exact (mul_le_mul (sineKernel_off hb hb1.le hd hx ht hfar) hu (abs_nonneg _)
      (by positivity)).trans (hh.trans (le_add_of_nonneg_left (by positivity)))

end OracleCount.KernelSlope
