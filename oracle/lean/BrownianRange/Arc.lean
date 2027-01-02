module

public import BrownianRange.Drift
public import Penalised.FastScanGaussian
public import Penalised.FastScanReflection
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-! # The arcsine law for one sign

Brownian motion stays nonnegative on [σ,τ] with probability at most arcsin(√(σ/τ))/π. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {α σ τ : ℝ}

private theorem radial : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r * exp (-r^2/2)) = 1 := by
  have hd (r : ℝ) : HasDerivAt (fun r => -exp (-r^2/2)) (r * exp (-r^2/2)) r := by
    have := ((((hasDerivAt_pow 2 r).neg).div_const 2).exp).neg
    refine this.congr_deriv ?_
    simp; ring
  have h0 : ∀ r ∈ Ioi (0:ℝ), 0 ≤ r * exp (-r^2/2) := fun r hr =>
    mul_nonneg (le_of_lt hr) (exp_pos _).le
  have ht : Tendsto (fun r : ℝ => -exp (-r^2/2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r^2/2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
    simpa [Function.comp_def, neg_div] using this
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun r _ => hd r) h0 ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using h0 r hr),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) h0 ht]
  simp

/-- A cone of half angle α has standard Gaussian mass at most α/π. -/
theorem cone (h0 : 0 < α) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p | cos α * |p.2| ≤ sin α * p.1} ≤
      ENNReal.ofReal (α/π) := by
  have hA : MeasurableSet {p : ℝ × ℝ | cos α * |p.2| ≤ sin α * p.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod, withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_comp_polarCoord_symm]
  have hb : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ({p : ℝ × ℝ | cos α * |p.2| ≤ sin α * p.1}.indicator
        (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) (polarCoord.symm p)) ≤
      ENNReal.ofReal (p.1 * exp (-p.1^2/2)) *
        (Icc (-α) α).indicator (fun _ => ENNReal.ofReal (1/(2*π))) p.2 := by
    rintro ⟨r, θ⟩ hp
    obtain ⟨hr, hθ⟩ : 0 < r ∧ θ ∈ Ioo (-π) π := by simpa [polarCoord] using hp
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hc : (r * cos θ, r * sin θ) ∈ {p : ℝ × ℝ | cos α * |p.2| ≤ sin α * p.1}
    · have hθα : θ ∈ Icc (-α) α := by
        have h2 : cos α * |sin θ| ≤ sin α * cos θ := by
          have h3 : cos α * |r * sin θ| ≤ sin α * (r * cos θ) := hc
          rw [abs_mul, abs_of_pos hr] at h3
          exact le_of_mul_le_mul_left (by linarith) hr
        have h4 : |sin θ| = sin |θ| := by
          rcases le_total 0 θ with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h hθ.2.le)]
          · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h hθ.1.le)]
        have h5 : sin (|θ| - α) ≤ 0 := by
          rw [sin_sub, cos_abs, ← h4]; linarith
        have h6 : |θ| < π := abs_lt.2 hθ
        refine abs_le.1 (not_lt.1 fun h => ?_)
        exact absurd h5 (not_le.2 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
      rw [indicator_of_mem hc, indicator_of_mem hθα, gaussianPDF, gaussianPDF,
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have h7 : (√(2*π))⁻¹ * (√(2*π))⁻¹ = 1/(2*π) := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
      have h8 : exp (-(r*cos θ)^2/2) * exp (-(r*sin θ)^2/2) = exp (-r^2/2) := by
        rw [← exp_add]; congr 1
        have := sin_sq_add_cos_sq θ
        linear_combination (-r^2/2) * this
      rw [← h7, ← h8]; ring
    · rw [indicator_of_notMem hc, mul_zero]; exact zero_le
  have ht : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  refine (setLIntegral_mono' ht hb).trans ?_
  have hg : Measurable fun θ : ℝ => (Icc (-α) α).indicator (fun _ => ENNReal.ofReal (1/(2*π))) θ :=
    measurable_const.indicator measurableSet_Icc
  have : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r * exp (-r^2/2))) (by fun_prop)
      hg.aemeasurable, radial, one_mul]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp; ring

open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas past_future)
open TauCeti.Probability

/-- Minus the increments from time 0. -/
private def down (t : ℝ≥0) (q : Path) : ℝ := -(q t - q 0)

private theorem down_cont (q : Path) : Continuous fun t => down t q := by unfold down; fun_prop

private theorem down_filtered : ∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Path),
    IsFilteredPreBrownianReal ℱ down wiener := by
  have h := (wiener_brownian.shift 0).toIsPreBrownianReal.neg
  have e : -(fun (t : ℝ≥0) (W : Path) => W ((0+t : ℝ≥0):ℝ) - W ((0:ℝ≥0):ℝ)) = down := by
    funext t W; simp [down]
  rw [e] at h
  exact ⟨_, h.isFilteredPreBrownianReal_natural fun t => (((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).neg).stronglyMeasurable⟩

/-- **Brownian motion keeps the sign + on [σ,τ] with probability at most arcsin(√(σ/τ))/π.** -/
theorem stay (hσ : 0 < σ) (hτ : σ < τ) : wiener {W : Path | ∀ t ∈ Icc σ τ, 0 ≤ W t} ≤
    ENNReal.ofReal (arcsin √(σ/τ)/π) := by
  have hT := sub_pos.2 hτ
  have hτ0 := hσ.trans hτ
  let T : ℝ≥0 := (τ-σ).toNNReal
  have hT' : 0 < T := Real.toNNReal_pos.2 hT
  obtain ⟨ℱ, hF⟩ := down_filtered
  have d0 (q : Path) : down 0 q = 0 := by simp [down]
  have hr := Penalised.Extreme.Fast.ScanReflection.reflection hF down_cont d0 hT'
  have hM : Measurable (processRunningMax down T) :=
    (Penalised.Extreme.Fast.ScanReflection.adapted_max hF down_cont T).mono (ℱ.le T) le_rfl
  have hE : MeasurableSet {p : ℝ × Path | processRunningMax down T p.2 ≤ p.1} :=
    measurableSet_le (hM.comp measurable_snd) measurable_fst
  have hsub : {W : Path | ∀ t ∈ Icc σ τ, 0 ≤ W t} ⊆ (fun W : Path => (W σ, advance σ W)) ⁻¹'
      {p | processRunningMax down T p.2 ≤ p.1} := by
    intro W hW
    change processRunningMax down T (advance σ W) ≤ W σ
    refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 : (s:ℝ) ≤ τ-σ := by
      have := NNReal.coe_le_coe.2 hs.2
      rwa [Real.coe_toNNReal _ hT.le] at this
    have := hW (σ+s) ⟨by linarith [s.2], by linarith⟩
    simp only [down, advance, ContinuousMap.coe_mk, NNReal.coe_nonneg, max_eq_left, max_self,
      add_zero, sub_self, sub_zero]
    linarith
  have hC : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ p.1} :=
    measurableSet_le (by fun_prop) measurable_fst
  have hD : MeasurableSet {q : ℝ × ℝ | cos (arcsin √(σ/τ)) * |q.2| ≤ sin (arcsin √(σ/τ)) * q.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hq0 : 0 < σ/τ := by positivity
  have hq1 : σ/τ < 1 := (div_lt_one hτ0).2 hτ
  have g (v : ℝ) (hv : 0 ≤ v) : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map fun x => √v*x := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hv, hv])
  calc _ ≤ _ := measure_mono hsub
    _ = ((gaussianReal 0 σ.toNNReal).prod wiener) {p | processRunningMax down T p.2 ≤ p.1} := by
        rw [← (past_future hσ.le).map_eq, Measure.map_apply_of_aemeasurable
          (past_future hσ.le).aemeasurable hE]
    _ = ((gaussianReal 0 σ.toNNReal).prod (gaussianReal 0 T)) {p | |p.2| ≤ p.1} := by
        rw [Measure.prod_apply hE, Measure.prod_apply hC]
        refine lintegral_congr fun x => ?_
        have h1 := hr.measure_mem_eq (measurableSet_Iic (a := x))
        have h2 := (hF.hasLaw_eval T).measure_eq (p := fun y => |y| ≤ x)
          (measurableSet_le (by fun_prop) measurable_const)
        exact h1.trans h2
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1))
          {q | cos (arcsin √(σ/τ)) * |q.2| ≤ sin (arcsin √(σ/τ)) * q.1} := by
        rw [g σ hσ.le, g (τ-σ) hT.le, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_apply (by fun_prop) hC]
        congr 1
        ext ⟨x, y⟩
        have e1 : sin (arcsin √(σ/τ)) = √σ/√τ := by
          rw [sin_arcsin (by linarith [Real.sqrt_nonneg (σ/τ)]) (Real.sqrt_le_one.2 hq1.le),
            Real.sqrt_div hσ.le]
        have e2 : cos (arcsin √(σ/τ)) = √(τ-σ)/√τ := by
          rw [cos_arcsin, Real.sq_sqrt hq0.le, ← Real.sqrt_div hT.le]
          congr 1; field_simp
        have hs := Real.sqrt_pos.2 hτ0
        simp only [mem_preimage, Prod.map_apply, mem_ofPred_eq, e1, e2, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    _ ≤ _ := cone (arcsin_pos.2 (Real.sqrt_pos.2 hq0))

end OracleCount.BrownianRange
