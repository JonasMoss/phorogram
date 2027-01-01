module

public import TautString.HistRisk
public import LineRisk.MidLimit

/-! # The risk on a part of [0,1]

`part_risk`: the loss over a measurable set K ⊂ [0,1] times n^{2/3} has mean tending to
G ∫_K (g|g'|)^{2/3}. The means converge at each point, and the total converges. So the integral over a
part converges. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

theorem part_risk (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi)
    (hS : HistOf f lo hi S H) (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (hT : T = S ∨ T = H) {K : Set ℝ}
    (hK : MeasurableSet K) :
    (∀ᶠ n in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => (T n p.1 p.2 - ext f p.2)^2)
      ((GeneralPilot.sampleLaw f n).prod unitVol)) ∧
    Tendsto (fun n => cube n^2 * ∫ p, (T n p.1 p.2 - ext f p.2)^2
      ∂(GeneralPilot.sampleLaw f n).prod (unitVol.restrict K)) atTop
      (𝓝 (tautG * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol)) := by
  have := hf.prob
  have hle (n : ℕ) : (GeneralPilot.sampleLaw f n).prod (unitVol.restrict K) ≤ (GeneralPilot.sampleLaw f n).prod unitVol :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  obtain ⟨h1, h2⟩ := slope_risk hf hp hl hr' hS.slope
  have hint : Integrable (fun x => tautG * (f x * |deriv f x|)^(2/3:ℝ)) unitVol := by
    refine Integrable.const_mul ?_ _
    have g1 : Integrable f unitVol := hf.ac.continuousOn.intervalIntegrable.1
    have g2 : Integrable (fun x => deriv f x^2) unitVol := hf.sq.1
    refine (g1.add g2).mono' (((g1.aestronglyMeasurable.aemeasurable.mul
      (continuous_abs.measurable.comp (measurable_deriv f)).aemeasurable).pow_const _).aestronglyMeasurable) ?_
    rw [unitVol, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx => ?_
    have h0 := hf.nonneg x (Ioc_subset_Icc_self hx)
    have h1 := LineRisk.rpow_young h0 (abs_nonneg (deriv f x))
    rw [sq_abs] at h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg h0 (abs_nonneg _)) _)]
    exact h1
  have h2' : Tendsto (fun n => ∫ x, pointRisk f S n x ∂unitVol) atTop
      (𝓝 (∫ x, tautG * (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol)) := by
    rw [integral_const_mul]
    convert h2 using 3
    rw [roughness, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hpr (n : ℕ) (x : ℝ) : 0 ≤ pointRisk f S n x :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun X => sq_nonneg _)
  have h5 := GridGeneral.pratt_eventually (φ := fun n => K.indicator (pointRisk f S n)) (H := pointRisk f S)
    (φ' := K.indicator fun x => tautG * (f x * |deriv f x|)^(2/3:ℝ)) hint
    (h1.mono fun n h => ⟨h.2.aestronglyMeasurable.indicator hK, h.2, fun x =>
      ⟨indicator_nonneg (fun x _ => hpr n x) x, indicator_le_self' (fun x _ => hpr n x) x⟩⟩)
    ((slope_point hf hp hl hr' hS.slope).mono fun x hx => by
      by_cases h : x ∈ K
      · simpa only [indicator_of_mem h] using hx
      · simpa only [indicator_of_notMem h] using tendsto_const_nhds)
    (slope_point hf hp hl hr' hS.slope) h2'
  simp only [integral_indicator hK, integral_const_mul] at h5
  simp only [sq_abs] at h1
  have hs2 : Tendsto (fun n => cube n^2 * ∫ p, (S n p.1 p.2 - ext f p.2)^2
      ∂(GeneralPilot.sampleLaw f n).prod (unitVol.restrict K)) atTop
      (𝓝 (tautG * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol)) := by
    refine h5.congr' (h1.mono fun n h => ?_)
    beta_reduce
    rw [integral_prod_symm _ (h.1.mono_measure (hle n))]
    simp only [pointRisk, sq_abs]
    rw [integral_const_mul]
  rcases hT with rfl | rfl
  · exact ⟨h1.mono fun n h => h.1, hs2⟩
  obtain ⟨h3, h4⟩ := hist_near hf hp hl hr' hS
  have hi := (rule_risk hf hp hl hr' hS T (.inr rfl)).1
  have h4' : Tendsto (fun n => cube n^2 * ∫ p, (T n p.1 p.2 - S n p.1 p.2)^2
      ∂(GeneralPilot.sampleLaw f n).prod (unitVol.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (.of_forall fun n => ?_)
      (h3.mono fun n h => ?_)
    · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (integral_mono_measure (hle n) (ae_of_all _ fun _ => sq_nonneg _) h)
        (sq_nonneg _)
  refine ⟨hi, tendsto_of_close h4' hs2 (mul_nonneg tautG_pos.le (integral_nonneg_of_ae ?_))
    fun η hη => ?_⟩
  · refine ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    exact ae_of_all _ fun x hx => Real.rpow_nonneg
      (mul_nonneg (hf.nonneg x (Ioc_subset_Icc_self hx)) (abs_nonneg _)) _
  filter_upwards [h1, h3, hi] with n ⟨i1, _⟩ i2 i3
  replace i1 := i1.mono_measure (hle n)
  replace i2 := i2.mono_measure (hle n)
  replace i3 := i3.mono_measure (hle n)
  have e (a b : ℝ) : (1+1/η)*(cube n^2*a) + η*(cube n^2*b) = cube n^2*((1+1/η)*a + η*b) := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (cube n)), e, ← integral_sub i3 i1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i1.const_mul _)]
  exact (abs_integral_le_integral_abs).trans (integral_mono (i3.sub i1).abs
    ((i2.const_mul _).add (i1.const_mul _)) fun p => sq_close hη _ _ _)

/-- The same statement for the mean of the integral over K as an extended number. -/
theorem part_lintegral (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi)
    (hS : HistOf f lo hi S H) (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (hT : T = S ∨ T = H) {K : Set ℝ}
    (hK : MeasurableSet K) : Tendsto (fun n => ENNReal.ofReal (cube n^2) * ∫⁻ X, (∫⁻ x in K ∩ Ioc 0 1,
      ENNReal.ofReal ((T n X x - ext f x)^2)) ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x in K ∩ Ioc 0 1, (f x * |deriv f x|)^(2/3:ℝ)))) := by
  have := hf.prob
  obtain ⟨h1, h2⟩ := part_risk hf hp hl hr' hS T hT hK
  have e : unitVol.restrict K = volume.restrict (K ∩ Ioc 0 1) := by
    rw [unitVol, Measure.restrict_restrict hK]
  rw [e] at h2
  refine (ENNReal.tendsto_ofReal h2).congr' (h1.mono fun n h => ?_)
  have h3 := h.mono_measure (Measure.prod_mono (le_refl (GeneralPilot.sampleLaw f n))
    (Measure.restrict_le_self (s := K)))
  rw [e] at h3
  beta_reduce
  rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_eq_lintegral_ofReal h3
    (ae_of_all _ fun _ => sq_nonneg _), lintegral_prod _ h3.aestronglyMeasurable.aemeasurable.ennreal_ofReal]

end OracleCount.StringLine
