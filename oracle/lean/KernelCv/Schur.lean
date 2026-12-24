module

public import KernelPilot.Kernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The Schur bound

A nonnegative kernel whose row and column integrals are at most 1 does not increase the norm of
L²(μ). -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Cauchy–Schwarz for a weight of total mass at most 1. -/
theorem lintegral_weight_sq {w v : α → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (h1 : ∫⁻ x, w x ∂μ ≤ 1) : (∫⁻ x, w x * v x ∂μ) ^ 2 ≤ ∫⁻ x, w x * v x ^ 2 ∂μ := by
  have e (u : α → ℝ≥0∞) (hu : Measurable u) :
      ∫⁻ x, w x * u x ∂μ = ∫⁻ x, u x ∂(μ.withDensity w) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hu]; rfl
  rw [e v hv, e _ (hv.pow_const 2)]
  refine (lintegral_sq_le _ hv.aemeasurable).trans ?_
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact mul_le_of_le_one_left zero_le h1

/-- **The Schur bound.** -/
theorem schur_bound [SFinite μ] {K : α → α → ℝ} (hK : Measurable (Function.uncurry K))
    (h0 : ∀ x t, 0 ≤ K x t) (hr : ∀ x, ∫⁻ t, ENNReal.ofReal (K x t) ∂μ ≤ 1)
    (hc : ∀ t, ∫⁻ x, ENNReal.ofReal (K x t) ∂μ ≤ 1) {u : α → ℝ} (hm : Measurable u)
    (hu : MemLp u 2 μ) :
    MemLp (fun x => ∫ t, K x t * u t ∂μ) 2 μ ∧
      ∫ x, (∫ t, K x t * u t ∂μ) ^ 2 ∂μ ≤ ∫ x, u x ^ 2 ∂μ := by
  have hs : StronglyMeasurable fun x => ∫ t, K x t * u t ∂μ :=
    (hK.mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right
  have hKe : Measurable (Function.uncurry fun x t => ENNReal.ofReal (K x t)) := hK.ennreal_ofReal
  have h1 (x : α) : ‖∫ t, K x t * u t ∂μ‖ₑ ^ 2 ≤
      ∫⁻ t, ENNReal.ofReal (K x t) * ‖u t‖ₑ ^ 2 ∂μ := by
    refine le_trans ?_ (lintegral_weight_sq (hKe.comp measurable_prodMk_left) hm.eNorm (hr x))
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t => ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal (h0 x t)]
  have h2 : ∫⁻ x, ‖∫ t, K x t * u t ∂μ‖ₑ ^ 2 ∂μ ≤ ∫⁻ t, ‖u t‖ₑ ^ 2 ∂μ := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_lintegral_swap
      (hKe.mul ((hm.eNorm.pow_const 2).comp measurable_snd)).aemeasurable]
    refine lintegral_mono fun t => ?_
    have h3 : Measurable fun x => ENNReal.ofReal (K x t) := hKe.comp measurable_prodMk_right
    rw [lintegral_mul_const _ h3]
    exact mul_le_of_le_one_left zero_le (hc t)
  have e2 : ∫⁻ t, ‖u t‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ t, u t ^ 2 ∂μ) := by
    simp_rw [enorm_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hu.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  rw [e2] at h2
  simp_rw [enorm_sq] at h2
  have hi : Integrable (fun x => (∫ t, K x t * u t ∂μ) ^ 2) μ := by
    refine ⟨(hs.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h2

end OracleCount.KernelCv
