/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/BrownianMotion/ReflectionHitting/ReflectionLaw.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Distributions.Levy.Cdf
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section HittingAndReflection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma hasLaw_of_laplace_nnreal {Y : Ω → ℝ≥0} [IsProbabilityMeasure P] (hY : Measurable Y)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam → ∫ ω, exp (-lam * (Y ω : ℝ)) ∂P = mgf id ν (-lam)) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) ν P := by
  let ν₀ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmap_ν₀ : ν₀.map (fun x : ℝ≥0 ↦ (x : ℝ)) = ν := by
    dsimp [ν₀]
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hsupp] with x hx
    simp [hx]
  have heq_nnreal : P.map Y = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    rw [integral_map hY.aemeasurable (by fun_prop), hlap lam hlam, ← hmap_ν₀, mgf,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    simp [id_eq]
  refine ⟨(NNReal.continuous_coe.measurable.comp hY).aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Y ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Y := rfl
  rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable hY, heq_nnreal, hmap_ν₀]

private lemma gaussianReal_abs_Ici_eq_two_mul {T : ℝ≥0} (hT : T ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 T) {x : ℝ | a ≤ |x|} = 2 * (gaussianReal 0 T) (Ici a) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hT
  have hneg : (gaussianReal 0 T).neg = gaussianReal 0 T := by
    rw [Measure.neg_def]
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := T)
  calc (gaussianReal 0 T) {x : ℝ | a ≤ |x|}
      = (gaussianReal 0 T).map (|·|) (Ici a) :=
        (Measure.map_apply continuous_abs.measurable measurableSet_Ici).symm
    _ = (gaussianReal 0 T).restrict (Ici 0) (Ici a) +
          (gaussianReal 0 T).restrict (Ici 0) (Ici a) := by
        rw [Measure.map_abs_eq_restrict_add_restrict, hneg,
          Measure.restrict_congr_set Ioi_ae_eq_Ici, add_apply]
    _ = 2 * (gaussianReal 0 T) (Ici a) := by
        rw [Measure.restrict_apply measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr ha),
          two_mul]

private lemma levyMeasure_Iic_eq_gaussianReal_abs {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    levyMeasure 0 (a ^ 2) (Iic (T : ℝ)) = (gaussianReal 0 T) {x : ℝ | a ≤ |x|} := by
  let _ := isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have := nullSingletonClass_gaussianReal (μ := 0) hT.ne'
  rw [gaussianReal_abs_Ici_eq_two_mul hT.ne' ha.le,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change (levyMeasure 0 (a ^ 2)).real (Iic (T : ℝ)) = 2 * (gaussianReal 0 T).real (Ici a)
  rw [← cdf_eq_real, cdf_levyMeasure_eq (pow_pos ha 2) 0 (T : ℝ),
    ite_eq_right (not_le.mpr (NNReal.coe_pos.mpr hT)), sub_zero, sqrt_div (sq_nonneg a),
    sqrt_sq ha.le, measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_gaussianReal 0 hT.ne' a,
    sub_zero, mul_div_cancel₀ _ two_ne_zero]

private lemma ae_levelPassageTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, levelPassageTime W a ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hτ_meas : Measurable (levelPassageTime W a) :=
    measurable_levelPassageTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
    simpa [driftedBrownian_zero_one] using
      hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha

/-- **Lévy first-passage law for driftless Brownian motion**: for `0 < a`, the finite-part
evaluation `ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)` has law `levyMeasure 0 (a ^ 2)`. -/
theorem hasLaw_levelPassageTime_levyMeasure (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    HasLaw (fun ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))
      (levyMeasure 0 (a ^ 2)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have hτ_meas : Measurable (levelPassageTime W a) :=
    measurable_levelPassageTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  have hae_fin := ae_levelPassageTime_lt_top hW hcont h0 ha
  refine hasLaw_of_laplace_nnreal (Y := fun ω ↦ (levelPassageTime W a ω).untopD 0)
    (hτ_meas.untopD 0)
    ((ae_lt_levyMeasure 0 (a ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 0 ha hlam
  simp only [driftedBrownian_zero_one] at hlap
  have hcongr : (fun ω ↦ exp (-lam * (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | levelPassageTime W a ω' < ⊤}.indicator
        (fun ω' ↦ exp (-lam * (((levelPassageTime W a ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae_fin.mono fun ω (hω : _ ∈ {ω' | _ < ⊤}) ↦ (indicator_of_mem hω _).symm
  rw [integral_congr_ae hcongr, hlap, mgf_id_levyMeasure (pow_pos ha 2) 0 (neg_nonpos.mpr hlam)]
  congr 1
  have hrad : -2 * a ^ 2 * (-lam) = a ^ 2 * (2 * lam) := by ring
  rw [zero_mul, zero_sub, zero_pow two_ne_zero, zero_add, zero_sub, hrad,
    sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  ring

/-- **First-passage distribution identity via absolute terminal value**: for `0 < a` and `0 < T`,
`P {τ^W_a ≤ T} = P {a ≤ |W T|}`. -/
theorem measure_levelPassageTime_le_eq_abs (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    P {ω | levelPassageTime W a ω ≤ T} = P {ω | a ≤ |W T ω|} := by
  have hlaw_τ := hW.hasLaw_levelPassageTime_levyMeasure hcont h0 ha
  let Y : Ω → ℝ := fun ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)
  have hset_ae : {ω | levelPassageTime W a ω ≤ T} =ᵐ[P] {ω | Y ω ≤ (T : ℝ)} := by
    filter_upwards [ae_levelPassageTime_lt_top hW hcont h0 ha] with ω hω
    dsimp [Y]
    cases hval : levelPassageTime W a ω with
    | top => exact False.elim (hω.ne hval)
    | coe u =>
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.trans NNReal.coe_le_coe.symm
  rw [measure_congr hset_ae, hlaw_τ.measure_eq measurableSet_Iic,
    show {x : ℝ | x ≤ (T : ℝ)} = Iic (T : ℝ) from rfl,
    levyMeasure_Iic_eq_gaussianReal_abs ha hT,
    (hW.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable)]

private lemma processRunningMax_nonneg_of_zero {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω = 0) (T : ℝ≥0) :
    0 ≤ processRunningMax X T ω :=
  h0 ▸ le_processRunningMax_of_mem_Icc hcont ⟨le_rfl, T.val_nonneg⟩

/-- **Bachelier's reflection identity (absolute-value form)**: for `0 < T` and `0 ≤ a`,
`P {a ≤ processRunningMax W T} = P {a ≤ |W T|}`. -/
theorem measure_le_processRunningMax_eq_abs (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ processRunningMax W T ω} = P {ω | a ≤ |W T ω|} := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h1 : {ω | 0 ≤ processRunningMax W T ω} = univ :=
      eq_univ_of_forall fun ω ↦ processRunningMax_nonneg_of_zero (hcont ω) (h0 ω) T
    have h2 : {ω | 0 ≤ |W T ω|} = univ :=
      eq_univ_of_forall fun ω ↦ mem_ofPred_eq.mpr (abs_nonneg _)
    rw [h1, h2]
  · have hdual : {ω | a ≤ processRunningMax W T ω} = {ω | levelPassageTime W a ω ≤ T} := by
      ext ω
      exact (levelPassageTime_le_iff_le_processRunningMax (hcont ω) T a).symm
    rw [hdual, hW.measure_levelPassageTime_le_eq_abs hcont h0 ha_pos hT]

end HittingAndReflection

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

end ProbabilityTheory
