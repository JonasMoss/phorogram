import CountCurve.Choice

/-! # The mean loss of the choice against hindsight, at one sample size -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {w τ C a : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : (Fin n → ℝ) → Numbers w}

theorem hindsight_le (X : Fin n → ℝ) (k : Numbers w) : hindsight f c X ≤ listLoss f c k X :=
  ciInf_le ⟨0, forall_mem_range.mpr fun _ => histLoss_nonneg _ _ _⟩ k

theorem hindsight_attained (hw : 0 < w) (X : Fin n → ℝ) (k : Numbers w) :
    ∃ o, listLoss f c o X = hindsight f c X := by
  have := numbers_finite hw
  have : Nonempty (Numbers w) := ⟨k⟩
  exact exists_eq_ciInf_of_finite

theorem choice_meas (hK : ∀ k, MeasurableSet {X | K X = k}) (h : H1Density f) (hw : 0 < w)
    (hc : Fits w τ c) : Measurable fun X => listLoss f c (K X) X := by
  have := numbers_finite hw
  intro s hs
  have e : (fun X => listLoss f c (K X) X) ⁻¹' s =
      ⋃ i, {X | K X = i} ∩ listLoss f c i ⁻¹' s := by ext X; simp
  rw [e]
  exact MeasurableSet.iUnion fun i => (hK i).inter (hc.loss_meas hw h i hs)

variable (H : Control f n w C a R Z) (h : H1Density f) (hw : 0 < w) (hC : 0 < C) (ha : 0 < a)
  (hc : Fits w τ c) (hK : PerfectChoice f c K)
include H h hw hC ha hc

theorem Control.width_le : ∀ᵐ X ∂sampleLaw f n, ∀ k, w^2 ≤ listLoss f c k X / a := by
  filter_upwards [H.all] with X hX k
  have h1 := (hX k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.1
  have hk : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  have h2 : w^2 ≤ 1/((k:ℕ):ℝ)^2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ hw.le ((le_div_iff₀ hk).mpr (by linarith [k.2.2])) 2
  refine h2.trans ?_
  rw [le_div_iff₀ ha]
  exact (le_of_eq (by ring)).trans h1

theorem Control.choice_int (hK : ∀ k, MeasurableSet {X | K X = k}) (_ : 0 ≤ τ) :
    Integrable (fun X => listLoss f c (K X) X) (sampleLaw f n) ∧
    Integrable (hindsight f c) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  have hb : ∀ᵐ X ∂sampleLaw f n, ∀ k, ‖listLoss f c k X‖ ≤ C*((τ + Z X) + 1) := by
    filter_upwards [H.loss_le h hw hC hc] with X hX k
    rw [Real.norm_of_nonneg (show 0 ≤ listLoss f c k X from histLoss_nonneg _ _ _)]
    refine (hX k).trans ?_
    have hk : (1:ℝ) ≤ (k:ℕ) := by exact_mod_cast k.2.1
    gcongr
    exact div_le_one_of_le₀ (one_le_pow₀ hk) (by positivity)
  have hd : Integrable (fun X => C*((τ + Z X) + 1)) (sampleLaw f n) :=
    (((integrable_const τ).add (H.Z_int h)).add (integrable_const 1)).const_mul C
  have := numbers_finite hw
  refine ⟨hd.mono' (choice_meas hK h hw hc).aestronglyMeasurable (hb.mono fun X hX => hX _),
    hd.mono' (Measurable.iInf fun k => hc.loss_meas hw h k).aestronglyMeasurable ?_⟩
  filter_upwards [hb] with X hX
  obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c) hw X (K X)
  rw [← ho]; exact hX o

/-- Hindsight pays at least a fixed multiple of w², and at most the loss of the choice. -/
theorem Control.hindsight_ge (hK : ∀ k, MeasurableSet {X | K X = k}) (hτ : 0 ≤ τ) :
    a*w^2 ≤ ∫ X, hindsight f c X ∂sampleLaw f n ∧
    ∫ X, hindsight f c X ∂sampleLaw f n ≤ ∫ X, listLoss f c (K X) X ∂sampleLaw f n := by
  have := sampleLaw_prob h n
  obtain ⟨i1, i2⟩ := H.choice_int h hw hC ha hc hK hτ
  refine ⟨?_, integral_mono i2 i1 fun X => hindsight_le X _⟩
  have := integral_mono_ae (integrable_const (a*w^2)) i2 ((H.width_le h hw hC ha hc).mono fun X hX => by
    obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c) hw X (K X)
    have := hX o
    rw [← ho]
    rw [le_div_iff₀ ha] at this; linarith)
  simpa using this

include hK

/-- The loss of the choice on almost every sample. The number e is free. -/
theorem Control.choice_le {e : ℝ} (he : 0 < e) : ∀ᵐ X ∂sampleLaw f n,
    (1 - 2*e*(1+C/a))*listLoss f c (K X) X ≤ (1 + 2*e*(1+C/a))*hindsight f c X +
      4*C/e*Z X + 4*(C/e+e*C)*(∫ Y, Z Y ∂sampleLaw f n) + 4*e*C*τ + 8*e*w^2 := by
  filter_upwards [H.dev_le h hw hC hc he, H.mean_dev h hw hC hc ha he] with X h1 h2
  obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c) hw X (K X)
  have h3 := H.regret h hw hC hc hK X o
  have a1 := abs_le.mp (h1 (K X))
  have a2 := abs_le.mp (h1 o)
  have b1 := abs_le.mp (h2 (K X))
  have b2 := abs_le.mp (h2 o)
  rw [ho] at h3 a2 b2
  have e1 : 4*C/e*Z X = 4*(C/e*Z X) := by ring
  rw [e1]
  linarith [a1.2, a2.1, b1.1, b2.2]

theorem Control.mean_le (hτ : 0 ≤ τ) (hn : 0 < n) {e : ℝ} (he : 0 < e) :
    (1 - 2*e*(1+C/a))*(∫ X, listLoss f c (K X) X ∂sampleLaw f n) ≤
      (1 + 2*e*(1+C/a))*(∫ X, hindsight f c X ∂sampleLaw f n) +
      (8*C/e+4*e*C)*(√C/(n*w)) + 4*e*C*τ + 8*e*w^2 := by
  have := sampleLaw_prob h n
  obtain ⟨i1, i2⟩ := H.choice_int h hw hC ha hc hK.meas hτ
  have hZ := H.Z_int h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := integral_mono_ae (i1.const_mul (1 - 2*e*(1+C/a)))
    (((((i2.const_mul (1 + 2*e*(1+C/a))).add (hZ.const_mul (4*C/e))).add (integrable_const
      (4*(C/e+e*C)*(∫ Y, Z Y ∂sampleLaw f n)))).add (integrable_const (4*e*C*τ))).add
      (integrable_const (8*e*w^2))) (H.choice_le h hw hC ha hc hK he)
  simp only [Pi.add_apply] at h0
  rw [integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_const_mul, integral_const_mul, integral_const_mul] at h0
  simp only [integral_const, probReal_univ, one_smul] at h0
  have h1 : ∫ Y, Z Y ∂sampleLaw f n ≤ √C/(n*w) := by
    have h2 := (mean_sqrt (μ := sampleLaw f n) H.int (fun X => sq_nonneg _)
      (M := C) (a := 1/(n*w)) (by positivity) (H.mean.trans_eq (by ring))).2
    simp only [Real.sqrt_sq (H.nonneg _)] at h2
    exact h2.trans_eq (by ring)
  have h3 : (4*C/e + 4*(C/e+e*C))*(∫ Y, Z Y ∂sampleLaw f n) ≤ (8*C/e+4*e*C)*(√C/(n*w)) := by
    rw [show 4*C/e + 4*(C/e+e*C) = 8*C/e+4*e*C by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

end OracleCount.CountCurve
