module

public import BrownianC.Main
public import Penalised.FastScanGaussian
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Exponential smoothing of a Brownian path: covariances

For a path w on [0,T] put F_t = ∫₀ᵗ e^{-b(t-s)} dw and G_t = ∫ₜᵀ e^{-b(s-t)} dw, both written after
integration by parts. The covariances of these two processes are computed from cov(W_s,W_t) = min(s,t). -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

/-- ∫₀ᵗ e^{-b(t-s)} dw(s), for w 0 = 0. -/
def fwd (b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := w t - ∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * w r

/-- ∫ₜᵀ e^{-b(s-t)} dw(s). -/
def bwd (b T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (b*(t-T)) * w T - w t + ∫ r in t..T, b * exp (b*(t-r)) * w r

variable {b s t T a c : ℝ}

theorem eval_joint : Measurable fun p : ℝ × Path => p.2 p.1 :=
  (show Continuous fun p : ℝ × Path => p.2 p.1 by fun_prop).measurable

theorem eval_L2 (ht : 0 ≤ t) : MemLp (fun W : Path => W t) 2 wiener :=
  (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two

theorem eval_mean (ht : 0 ≤ t) : ∫ W : Path, W t ∂wiener = 0 :=
  wiener_brownian.toIsPreBrownianReal.integral_eval ⟨t,ht⟩

theorem eval_cov (hs : 0 ≤ s) (ht : 0 ≤ t) : ∫ W : Path, W s * W t ∂wiener = min s t := by
  have h := wiener_brownian.toIsPreBrownianReal.covariance_eval ⟨s,hs⟩ ⟨t,ht⟩
  erw [covariance_eq_sub (eval_L2 hs) (eval_L2 ht)] at h
  erw [eval_mean hs] at h
  rw [zero_mul, sub_zero] at h
  exact h

theorem start_zero : ∀ᵐ W : Path ∂wiener, W 0 = 0 :=
  wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

/-! ### Integrals of the path against a weight -/

theorem prod_int {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 ≤ a) {Z : Path → ℝ}
    (hZ : MemLp Z 2 wiener) :
    Integrable (fun p : ℝ × Path => f p.1 * p.2 p.1 * Z p.2)
      ((volume.restrict (Ioc a c)).prod wiener) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × Path => f p.1 * p.2 p.1 * Z p.2)
      ((volume.restrict (Ioc a c)).prod wiener) :=
    ((hf.measurable.comp measurable_fst).mul eval_joint).aestronglyMeasurable.mul
      hZ.aestronglyMeasurable.comp_snd
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (fun W : Path => W s * Z W) wiener :=
    (eval_L2 hs).integrable_mul hZ
  have hq := hZ.integrable_sq
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [mul_assoc]
    exact (hi s (ha.trans hs.1.le)).const_mul _
  · refine Integrable.mono' (g := fun _ => M * (|c| + ∫ W, Z W ^ 2 ∂wiener)) (integrable_const _)
      hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 := ha.trans hs.1.le
    have hM' := hM s ⟨hs.1.le, hs.2⟩
    have hM0 := (norm_nonneg _).trans hM'
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h2 : (∫ W : Path, W s ^ 2 ∂wiener) = s := by
      have := eval_cov hs0 hs0
      simpa [sq] using this
    calc (∫ W : Path, ‖f s * W s * Z W‖ ∂wiener)
        ≤ ∫ W : Path, M * (W s ^ 2 + Z W ^ 2) ∂wiener := by
          refine integral_mono (by simpa only [mul_assoc] using ((hi s hs0).const_mul (f s)).norm)
            (((eval_L2 hs0).integrable_sq.add hq).const_mul M) fun W => ?_
          change ‖f s * W s * Z W‖ ≤ M * (W s ^ 2 + Z W ^ 2)
          rw [mul_assoc, norm_mul]
          refine mul_le_mul hM' ?_ (norm_nonneg _) hM0
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> nlinarith [sq_nonneg (W s + Z W), sq_nonneg (W s - Z W),
            sq_nonneg (W s), sq_nonneg (Z W)]
      _ = M * (s + ∫ W, Z W ^ 2 ∂wiener) := by
          rw [integral_const_mul, integral_add (eval_L2 hs0).integrable_sq hq, h2]
      _ ≤ _ := by
          gcongr
          exact hs.2.trans (le_abs_self c)

theorem weight_mul {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 ≤ a) (hac : a ≤ c) {Z : Path → ℝ}
    (hZ : MemLp Z 2 wiener) :
    (∫ W : Path, (∫ r in a..c, f r * W r) * Z W ∂wiener) =
      ∫ r in a..c, f r * ∫ W : Path, W r * Z W ∂wiener := by
  have h := integral_integral_swap (f := fun (r : ℝ) (W : Path) => f r * W r * Z W)
    (prod_int (c := c) hf ha hZ)
  simp only [intervalIntegral.integral_of_le hac, ← integral_mul_const, ← integral_const_mul,
    ← mul_assoc]
  exact h.symm

theorem weight_meas {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable fun W : Path => ∫ r in a..c, f r * W r := by
  have : StronglyMeasurable (Function.uncurry fun (W : Path) (r : ℝ) => f r * W r) :=
    ((hf.measurable.comp measurable_snd).mul
      (eval_joint.comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
  simp only [intervalIntegral]
  exact (this.integral_prod_right'.sub this.integral_prod_right').measurable

theorem weight_L2 {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 ≤ a) (hac : a ≤ c) :
    MemLp (fun W : Path => ∫ r in a..c, f r * W r) 2 wiener := by
  have hm := (weight_meas (a := a) (c := c) hf).aestronglyMeasurable (μ := wiener)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hj : Integrable (fun p : ℝ × Path => (f p.1 * p.2 p.1)^2)
      ((volume.restrict (Ioc a c)).prod wiener) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × Path => (f p.1 * p.2 p.1)^2)
        ((volume.restrict (Ioc a c)).prod wiener) :=
      (((hf.measurable.comp measurable_fst).mul eval_joint).pow_const 2).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [mul_pow]
      exact (eval_L2 (ha.trans hs.1.le)).integrable_sq.const_mul _
    · refine (((show Continuous fun s => f s^2 * s by fun_prop).integrableOn_Icc
        (a := a) (b := c)).mono_set Ioc_subset_Icc_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 := ha.trans hs.1.le
      have h2 : (∫ W : Path, W s ^ 2 ∂wiener) = s := by
        have := eval_cov hs0 hs0
        simpa [sq] using this
      have h3 (W : Path) : ‖(f s * W s)^2‖ = f s^2 * W s^2 := by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      change _ = ∫ W : Path, ‖(f s * W s)^2‖ ∂wiener
      simp only [h3, integral_const_mul, h2]
  refine (hj.integral_prod_right.const_mul (c-a)).mono' (hm.pow 2) (Eventually.of_forall fun W => ?_)
  change _ ≤ (c-a) * ∫ r in Ioc a c, (f r * W r)^2
  rw [Real.norm_of_nonneg (sq_nonneg _), intervalIntegral.integral_of_le hac]
  have hc : Continuous fun r => f r * W r := by fun_prop
  have h1 := (hc.integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set Ioc_subset_Icc_self
  have h2 := ((hc.pow 2).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set Ioc_subset_Icc_self
  set q := ∫ r in Ioc a c, f r * W r
  rcases hac.eq_or_lt with h | h
  · subst h; simp [q]
  have h3 : 0 ≤ ∫ r in Ioc a c, (f r * W r - q/(c-a))^2 := integral_nonneg fun _ => sq_nonneg _
  have h4 : (∫ r in Ioc a c, (f r * W r - q/(c-a))^2) =
      (∫ r in Ioc a c, (f r * W r)^2) - q^2/(c-a) := by
    have : ∀ r, (f r * W r - q/(c-a))^2 =
        (f r * W r)^2 - (2*(q/(c-a)) * (f r * W r) - (q/(c-a))^2) := fun r => by ring
    simp only [this]
    have h5 : Integrable (fun r => 2*(q/(c-a)) * (f r * W r)) (volume.restrict (Ioc a c)) :=
      h1.const_mul _
    have h6 : Integrable (fun r => 2*(q/(c-a)) * (f r * W r) - (q/(c-a))^2)
      (volume.restrict (Ioc a c)) := h5.sub (integrable_const _)
    have h7 : Integrable (fun r => (f r * W r)^2) (volume.restrict (Ioc a c)) := h2
    rw [integral_sub h7 h6, integral_sub h5 (integrable_const _), integral_const_mul, integral_const]
    have hd : c - a ≠ 0 := (sub_pos.2 h).ne'
    simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hac, smul_eq_mul]
    change _ - (2*(q/(c-a)) * q - _) = _
    field_simp
    ring
  rw [h4, sub_nonneg, div_le_iff₀ (sub_pos.2 h)] at h3
  linarith

end OracleCount.BrownianRange
