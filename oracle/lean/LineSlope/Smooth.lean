module

public import LineSlope.Kernel
public import KernelCv.Kernels
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smoothed densities

`smoothed b f` is the mean of the normal kernel estimate with bandwidth b. It is again a density in
H¹(ℝ) (`smoothed_lineH1`), its slope is the smoothed slope (`smoothed_deriv`), and its squared
distance to f is o(b²) (`smoothed_near`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk
variable {f u : ℝ → ℝ} {b : ℝ}

/-- The function u smoothed with the normal kernel. -/
def smoothed (b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, gaussKernel b (x - y) * u y

theorem scaled_gauss (b x t : ℝ) :
    KernelCv.scaled (gaussKernel 1) b x t = gaussKernel b (x - t) := by
  rw [KernelCv.scaled, gaussKernel_eq, gaussKernel_eq, div_one, div_one]

theorem smoothed_eq (b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    smoothed b u x = ∫ t, KernelCv.scaled (gaussKernel 1) b x t * u t := by
  simp only [smoothed, scaled_gauss]

/-- Smoothing maps L² to L² and does not increase the norm. -/
theorem smoothed_memLp (hb : 0 < b) (hm : Measurable u) (hu : MemLp u 2 volume) :
    MemLp (smoothed b u) 2 volume ∧ ∫ x, smoothed b u x ^ 2 ≤ ∫ x, u x ^ 2 := by
  rw [show smoothed b u = _ from funext (smoothed_eq b u)]
  have hk := KernelCv.gauss_symKernel
  exact KernelCv.schur_bound (KernelCv.scaled_joint hk b) (KernelCv.scaled_nonneg hk hb)
    (fun x => (KernelCv.scaled_row hk hb x).le) (fun t => (KernelCv.scaled_col hk hb t).le) hm hu

theorem gauss_deriv_sub (b x y : ℝ) :
    HasDerivAt (fun x => gaussKernel b (x - y)) (slopeKernel b (x - y)) x := by
  have h1 : HasDerivAt (fun x => x - y) 1 x := (hasDerivAt_id x).sub_const y
  exact ((gaussKernel_deriv b (x - y)).comp x h1).congr_deriv (mul_one _)

/-- The slope of the smoothed density. -/
theorem smoothed_hasDeriv (h : LineH1 f) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (smoothed b f) (smoothed b (deriv f) x) x := by
  obtain ⟨M, hM⟩ := slopeKernel_bound hb
  have hf := h.density.integrable
  have hc := (gaussKernel_continuous b)
  have hs := slopeKernel_cont b
  have hF (x : ℝ) : Integrable fun y => gaussKernel b (x - y) * f y :=
    hf.bdd_mul (c := 1 / (b * √(2 * Real.pi))) (hc.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (gaussKernel_nonneg hb.le _)]; exact gaussKernel_le hb.le _)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (F := fun x y => gaussKernel b (x - y) * f y) (F' := fun x y => slopeKernel b (x - y) * f y)
    (bound := fun y => M * ‖f y‖) (s := univ) Filter.univ_mem
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) (hF x)
    ((hs.comp (by fun_prop : Continuous fun y => x - y)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun y z _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    (hf.norm.const_mul M) (ae_of_all _ fun y z _ => (gauss_deriv_sub b z y).mul_const (f y))
  exact h1.2.congr_deriv (smooth_slope h hb x)

theorem smoothed_deriv (h : LineH1 f) (hb : 0 < b) :
    deriv (smoothed b f) = smoothed b (deriv f) :=
  funext fun x => (smoothed_hasDeriv h hb x).deriv

theorem smoothed_slope_cont (h : LineH1 f) (hb : 0 < b) : Continuous (smoothed b (deriv f)) := by
  obtain ⟨M, hM⟩ := slopeKernel_bound hb
  have hs := slopeKernel_cont b
  have hf := h.density.integrable
  rw [show smoothed b (deriv f) = fun x => ∫ y, slopeKernel b (x - y) * f y from
    funext fun x => (smooth_slope h hb x).symm]
  refine continuous_of_dominated (bound := fun y => M * ‖f y‖)
    (fun x => (hs.comp (by fun_prop : Continuous fun y => x - y)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (fun x => ae_of_all _ fun y => ?_) (hf.norm.const_mul M)
    (ae_of_all _ fun y => ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · exact (hs.comp (by fun_prop)).mul continuous_const

/-- **The smoothed density is a density in H¹(ℝ).** -/
theorem smoothed_lineH1 (h : LineH1 f) (hb : 0 < b) : LineH1 (smoothed b f) := by
  have hk := gaussKernel_integrable hb
  have hf := h.density.integrable
  have e : smoothed b f =
      convolution f (gaussKernel b) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    simp only [smoothed, convolution, ContinuousLinearMap.mul_apply', mul_comm]
  have h1 : ∫ x, gaussKernel b x = 1 := by
    have h2 := KernelCv.scaled_col KernelCv.gauss_symKernel hb 0
    simp only [scaled_gauss, sub_zero] at h2
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gaussKernel_nonneg hb.le))
      hk.aestronglyMeasurable, h2, ENNReal.toReal_one]
  have hd := smoothed_memLp hb (measurable_deriv f) (deriv_memLp h)
  refine ⟨⟨fun x => integral_nonneg fun y =>
    mul_nonneg (gaussKernel_nonneg hb.le _) (h.density.nonneg y), ?_, ?_, ?_⟩, fun a c => ?_, ?_⟩
  · rw [e]; exact hf.integrable_convolution _ hk
  · rw [e, integral_convolution _ hf hk, ContinuousLinearMap.mul_apply', h.density.total, h1,
      one_mul]
  · exact (smoothed_memLp hb (lineH1_cont h).measurable (slopePair h).usq).1.integrable_sq
  · have hc : ContDiff ℝ 1 (smoothed b f) := contDiff_one_iff_deriv.mpr
      ⟨fun x => (smoothed_hasDeriv h hb x).differentiableAt,
        smoothed_deriv h hb ▸ smoothed_slope_cont h hb⟩
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  · rw [smoothed_deriv h hb]; exact hd.1.integrable_sq

/-- The smoothed density is close to f. -/
theorem smoothed_near (h : LineH1 f) : ∃ ρ : ℝ → ℝ, (∀ b, 0 ≤ ρ b) ∧ Tendsto ρ (𝓝 0) (𝓝 0) ∧
    ∀ b, 0 < b → ∫ x, (smoothed b f x - f x) ^ 2 ≤ b ^ 2 * ρ b := by
  obtain ⟨ρ, h0, h1, h2⟩ := KernelCv.bias_small KernelCv.gauss_symKernel (slopePair h)
  refine ⟨ρ, h0, h1, fun b hb => ?_⟩
  have hm : AEStronglyMeasurable (fun x => (smoothed b f x - f x) ^ 2) volume :=
    ((smoothed_memLp hb (lineH1_cont h).measurable (slopePair h).usq).1.sub
      (slopePair h).usq).aestronglyMeasurable.pow 2
  refine KernelCv.integral_le_of_lintegral hm (fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg b) (h0 b)) ?_
  simp only [smoothed_eq]
  exact h2 b hb

/-- The smoothed slope is close to the slope. -/
theorem smoothed_slope_near (h : LineH1 f) (hb : 0 < b) :
    ∫ x, (smoothed b (deriv f) x - deriv f x) ^ 2 ≤ (slopeBias (deriv f) b).toReal := by
  have hd := deriv_memLp h
  have hm : AEStronglyMeasurable (fun x => (smoothed b (deriv f) x - deriv f x) ^ 2) volume :=
    ((smoothed_memLp hb (measurable_deriv f) hd).1.sub hd).aestronglyMeasurable.pow 2
  refine KernelCv.integral_le_of_lintegral hm (fun _ => sq_nonneg _) ENNReal.toReal_nonneg ?_
  rw [ENNReal.ofReal_toReal (slopeBias_ne_top hd b)]
  simp_rw [← enorm_sq]
  exact slope_bias (measurable_deriv f) hd hb

end OracleCount.LineSlope
