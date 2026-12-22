module

public import KernelPilot.Kernel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-! # Squared bias of the Gaussian kernel

Symmetry turns the bias into half an average of second differences. Those are integrals of
differences of f', so their L² norm is controlled by the L² modulus of f'. Result:
∫ (K_b*f - f)² ≤ 4^{a-1} A² b^{2+2a}. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount

variable {f f' : ℝ → ℝ} {A a b : ℝ}

/-- f is absolutely continuous with derivative f' in L², and ‖f'(·+h) - f'‖₂ ≤ A|h|^a.

For 0 < a ≤ 1 this contains the Sobolev space H^{1+a}(ℝ). Indeed ‖f'(·+h) - f'‖² is
(2π)⁻¹ ∫ |e^{ihξ} - 1|² ξ² |f̂(ξ)|² dξ and |e^{iu} - 1| ≤ 2^{1-a}|u|^a, so A² = 4^{1-a}(2π)⁻¹ ∫ |ξ|^{2+2a}|f̂|²
works. This is `SobolevClass.modulusClass` in `Fourier`. Measurability of f' is no restriction, as f' only
matters up to null sets. -/
structure ModulusClass (f f' : ℝ → ℝ) (A a : ℝ) : Prop where
  meas : Measurable f'
  sq : MemLp f' 2 volume
  ftc : ∀ x y, f y - f x = ∫ t in x..y, f' t
  modulus : ∀ h, ∫ x, (f' (x + h) - f' x) ^ 2 ≤ (A * |h| ^ a) ^ 2

namespace ModulusClass

theorem intervalIntegrable (h : ModulusClass f f' A a) (x y : ℝ) :
    IntervalIntegrable f' volume x y :=
  ((h.sq.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem continuous (h : ModulusClass f f' A a) : Continuous f := by
  have h1 := (intervalIntegral.continuous_primitive h.intervalIntegrable 0).const_add (f 0)
  refine h1.congr fun y => ?_
  rw [← h.ftc]; ring

theorem modulus_lintegral (h : ModulusClass f f' A a) (s : ℝ) :
    ∫⁻ x, ‖f' (x + s) - f' (x - s)‖ₑ ^ 2 ≤ ENNReal.ofReal ((A * |2 * s| ^ a) ^ 2) := by
  have h1 := lintegral_sub_right_eq_self (μ := volume)
    (fun x => ‖f' (x + 2 * s) - f' x‖ₑ ^ 2) s
  have h2 (x : ℝ) : x - s + 2 * s = x + s := by ring
  simp only [h2] at h1
  rw [h1]
  simp_rw [enorm_sq]
  have hm : MemLp (fun x => f' (x + 2 * s) - f' x) 2 volume :=
    (h.sq.comp_measurePreserving (measurePreserving_add_right volume (2 * s))).sub h.sq
  rw [← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h.modulus _)

theorem second_difference_eq (h : ModulusClass f f' A a) (x u : ℝ) :
    f (x + u) + f (x - u) - 2 * f x = ∫ t in 0..u, (f' (x + t) - f' (x - t)) := by
  have e1 := h.ftc x (x + u)
  have e2 := h.ftc (x - u) x
  have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := u) f' x
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := u) f' x
  rw [add_zero] at h1
  rw [sub_zero] at h2
  have i1 : IntervalIntegrable (fun t => f' (x + t)) volume 0 u := by
    have := (h.intervalIntegrable x (x + u)).comp_add_left x
    simpa using this
  have i2 : IntervalIntegrable (fun t => f' (x - t)) volume 0 u := by
    have := (h.intervalIntegrable x (x - u)).comp_sub_left x
    simpa using this
  rw [intervalIntegral.integral_sub i1 i2, h1, h2, ← e1, ← e2]; ring

/-- **Second differences in L².** -/
theorem second_difference (h : ModulusClass f f' A a) (ha : 0 < a) (u : ℝ) :
    ∫⁻ x, ‖f (x + u) + f (x - u) - 2 * f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 ^ a * A ^ 2 / (1 + 2 * a) * |u| ^ (2 + 2 * a)) := by
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith)
    rw [abs_neg] at this
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr fun x => ?_
    congr 3; ring_nf
  have hmeas : Measurable fun p : ℝ × ℝ => ‖f' (p.1 + p.2) - f' (p.1 - p.2)‖ₑ ^ 2 :=
    ((h.meas.comp (measurable_fst.add measurable_snd)).sub
      (h.meas.comp (measurable_fst.sub measurable_snd))).eNorm.pow_const 2
  have hpt (x : ℝ) : ‖f (x + u) + f (x - u) - 2 * f x‖ₑ ^ 2 ≤
      ENNReal.ofReal u * ∫⁻ t in Ioc 0 u, ‖f' (x + t) - f' (x - t)‖ₑ ^ 2 := by
    rw [h.second_difference_eq, intervalIntegral.integral_of_le hu]
    have hm : Measurable fun t => f' (x + t) - f' (x - t) :=
      (h.meas.comp (measurable_const.add measurable_id)).sub
        (h.meas.comp (measurable_const.sub measurable_id))
    have h1 := lintegral_sq_le (volume.restrict (Ioc 0 u)) hm.eNorm.aemeasurable
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at h1
    refine le_trans ?_ h1
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hA : 0 ≤ A ^ 2 := sq_nonneg A
  have hval (t : ℝ) (ht : t ∈ Ioc 0 u) : (A * |2 * t| ^ a) ^ 2 = 4 ^ a * A ^ 2 * t ^ (2 * a) := by
    have h0 : 0 ≤ t := ht.1.le
    have h2 : ((2 : ℝ) ^ a) ^ 2 = 4 ^ a := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (t ^ a) ^ 2 = t ^ (2 * a) := by
      rw [← Real.rpow_two, ← Real.rpow_mul h0, mul_comm]
    rw [abs_of_nonneg (by linarith), Real.mul_rpow (by norm_num) h0, mul_pow, mul_pow, h2, h3]
    ring
  calc _ ≤ ∫⁻ x, ENNReal.ofReal u * ∫⁻ t in Ioc 0 u, ‖f' (x + t) - f' (x - t)‖ₑ ^ 2 :=
        lintegral_mono hpt
    _ = ENNReal.ofReal u * ∫⁻ t in Ioc 0 u, ∫⁻ x, ‖f' (x + t) - f' (x - t)‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ hmeas.lintegral_prod_right',
          lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ENNReal.ofReal u * ∫⁻ t in Ioc 0 u, ENNReal.ofReal (4 ^ a * A ^ 2 * t ^ (2 * a)) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
        exact (h.modulus_lintegral t).trans_eq (by rw [hval t ht])
    _ = ENNReal.ofReal u * ENNReal.ofReal (∫ t in Ioc 0 u, 4 ^ a * A ^ 2 * t ^ (2 * a)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).1
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ?_)
          have := ht.1
          change 0 ≤ 4 ^ a * A ^ 2 * t ^ (2 * a)
          positivity
    _ ≤ _ := by
        rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), ← ENNReal.ofReal_mul hu,
          Real.zero_rpow (by linarith), sub_zero, abs_of_nonneg hu]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [show 2 + 2 * a = 1 + (2 * a + 1) by ring,
          Real.rpow_add_of_nonneg hu zero_le_one (by linarith), Real.rpow_one, add_comm 1 (2 * a)]
        ring

/-- The bias as half an average of second differences. -/
theorem bias_eq (_h : ModulusClass f f' A a) (hf : Integrable f) (hb : 0 < b) (x : ℝ) :
    (∫ y, gaussKernel b (x - y) * f y) - f x =
      1 / 2 * ∫ z, (f (x + b * z) + f (x - b * z) - 2 * f x) ∂stdNormal := by
  have i1 := smooth_integrable b hf x hb
  have hneg : MeasurePreserving (fun z : ℝ => -z) stdNormal stdNormal :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have i2 : Integrable (fun z => f (x + b * z)) stdNormal := by
    have := hneg.integrable_comp_of_integrable i1
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp]; congr 1; ring
  have h2 : ∫ z, f (x + b * z) ∂stdNormal = ∫ z, f (x - b * z) ∂stdNormal := by
    have := hneg.integral_comp' (f := MeasurableEquiv.neg ℝ) (fun z => f (x - b * z))
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [MeasurableEquiv.neg_apply]; congr 1; ring
  have i3 : Integrable (fun z => f (x + b * z) + f (x - b * z)) stdNormal := i2.add i1
  rw [smooth_eq hb, integral_sub i3 (integrable_const _), integral_add i2 i1, h2]
  simp
  ring

/-- **Squared bias.** ∫ (K_b*f - f)² ≤ 4^{a-1} A² b^{2+2a}. -/
theorem bias (h : ModulusClass f f' A a) (hf : Integrable f) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) :
    ∫⁻ x, ‖(∫ y, gaussKernel b (x - y) * f y) - f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 ^ a / 4 * A ^ 2 * b ^ (2 + 2 * a)) := by
  have hc := h.continuous
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ‖f (p.1 + b * p.2) + f (p.1 - b * p.2) - 2 * f p.1‖ₑ ^ 2 := by
    have : Continuous fun p : ℝ × ℝ => f (p.1 + b * p.2) + f (p.1 - b * p.2) - 2 * f p.1 := by
      fun_prop
    exact this.measurable.eNorm.pow_const 2
  have hpt (x : ℝ) : ‖(∫ y, gaussKernel b (x - y) * f y) - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / 4) *
      ∫⁻ z, ‖f (x + b * z) + f (x - b * z) - 2 * f x‖ₑ ^ 2 ∂stdNormal := by
    have hm : Continuous fun z => f (x + b * z) + f (x - b * z) - 2 * f x := by fun_prop
    rw [h.bias_eq hf hb, eNorm_mul, mul_pow, enorm_sq (1 / 2)]
    have h1 := lintegral_sq_le stdNormal hm.measurable.eNorm.aemeasurable
    rw [measure_univ, one_mul] at h1
    rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    gcongr
    refine le_trans ?_ h1
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hC : 0 ≤ 4 ^ a * A ^ 2 / (1 + 2 * a) * b ^ (2 + 2 * a) := by positivity
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 / 4) *
          ∫⁻ z, ‖f (x + b * z) + f (x - b * z) - 2 * f x‖ₑ ^ 2 ∂stdNormal := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 4) *
          ∫⁻ z, (∫⁻ x, ‖f (x + b * z) + f (x - b * z) - 2 * f x‖ₑ ^ 2) ∂stdNormal := by
        rw [lintegral_const_mul _ hmeas.lintegral_prod_right',
          lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ z, ENNReal.ofReal (4 ^ a * A ^ 2 / (1 + 2 * a) *
          b ^ (2 + 2 * a)) * ENNReal.ofReal (|z| ^ (2 + 2 * a)) ∂stdNormal := by
        refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
        refine (h.second_difference ha (b * z)).trans_eq ?_
        rw [← ENNReal.ofReal_mul hC, abs_mul, abs_of_pos hb, Real.mul_rpow hb.le (abs_nonneg z)]
        ring_nf
    _ ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal (4 ^ a * A ^ 2 / (1 + 2 * a) *
          b ^ (2 + 2 * a)) * ENNReal.ofReal (1 + 2 * a)) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact normal_moment ha.le ha1
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have : 1 + 2 * a ≠ 0 := by linarith
        field_simp

end ModulusClass
end OracleCount
