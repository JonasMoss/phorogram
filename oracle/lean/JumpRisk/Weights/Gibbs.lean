module

public import JumpRisk.Interface
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Weighted means over a probability space

A function R > 0 on a probability space (Ω,μ) gives the weights R/∫R (`post`). `post_gibbs`: the
weighted mean of u is at most ∫R exp(u) - 1, plus log 1/μ(A), minus the mean of log R over A, for
every set A of positive measure. This replaces the tree by tree bound of `gibbs`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R u : Ω → ℝ} {B U : ℝ} {A : Set Ω}

/-- The mean of a positive function is positive. -/
theorem mean_pos {ν : Measure Ω} [NeZero ν] {v : Ω → ℝ} (hi : Integrable v ν)
    (h0 : ∀ᵐ ω ∂ν, 0 < v ω) : 0 < ∫ ω, v ω ∂ν := by
  refine (integral_pos_iff_support_of_nonneg_ae (h0.mono fun _ h => h.le) hi).2 ?_
  have h1 : ν (Function.support v)ᶜ = 0 := by
    have h2 : ∀ᵐ ω ∂ν, ω ∈ Function.support v := h0.mono fun _ h => h.ne'
    exact h2
  refine pos_iff_ne_zero.2 fun h2 => NeZero.ne ν (Measure.measure_univ_eq_zero.1 ?_)
  refine le_antisymm ?_ zero_le
  calc ν univ ≤ ν (Function.support v) + ν (Function.support v)ᶜ := by
        rw [← union_compl_self (Function.support v)]; exact measure_union_le _ _
    _ = 0 := by rw [h1, h2, add_zero]

/-- Jensen's inequality for the logarithm and a finite measure. -/
theorem log_mean {ν : Measure Ω} [IsFiniteMeasure ν] [NeZero ν] {v : Ω → ℝ} (hi : Integrable v ν)
    (h0 : ∀ᵐ ω ∂ν, 0 < v ω) (hl : Integrable (fun ω => Real.log (v ω)) ν) :
    ∫ ω, Real.log (v ω) ∂ν ≤ ν.real univ * Real.log ((∫ ω, v ω ∂ν) / ν.real univ) := by
  have hv := mean_pos hi h0
  have hm : 0 < ν.real univ := measureReal_univ_pos
  set m := ν.real univ
  set s := (∫ ω, v ω ∂ν) / m with hs
  have hs0 : 0 < s := div_pos hv hm
  have h1 : ∫ ω, Real.log (v ω) ∂ν ≤ ∫ ω, (v ω / s + (Real.log s - 1)) ∂ν := by
    refine integral_mono_ae hl ((hi.div_const s).add (integrable_const _)) (h0.mono fun ω h => ?_)
    have h2 := Real.log_le_sub_one_of_pos (div_pos h hs0)
    rw [Real.log_div h.ne' hs0.ne'] at h2
    simp only; linarith
  rw [integral_add (hi.div_const s) (integrable_const _), integral_div, integral_const,
    smul_eq_mul] at h1
  have h3 : (∫ ω, v ω ∂ν) / s = m := by rw [hs]; field_simp
  rw [h3] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

/-- The probability with density R/∫R. -/
def post (μ : Measure Ω) (R : Ω → ℝ) : Measure Ω :=
  μ.withDensity fun ω => ENNReal.ofReal (R ω / ∫ ω', R ω' ∂μ)

variable (hR : Measurable R) (hb : ∀ᵐ ω ∂μ, 0 < R ω ∧ R ω ≤ B)
include hR hb

theorem weight_int : Integrable R μ :=
  .of_bound hR.aestronglyMeasurable B (hb.mono fun ω h => by
    rw [Real.norm_of_nonneg h.1.le]; exact h.2)

theorem weight_pos : 0 < ∫ ω, R ω ∂μ := mean_pos (weight_int hR hb) (hb.mono fun _ h => h.1)

theorem post_integral (v : Ω → ℝ) :
    ∫ ω, v ω ∂post μ R = (∫ ω, v ω * R ω ∂μ) / ∫ ω, R ω ∂μ := by
  rw [post, integral_withDensity_eq_integral_toReal_smul (hR.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (hb.mono fun ω h => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg h.1.le (weight_pos hR hb).le)]
  ring

theorem post_prob : IsProbabilityMeasure (post μ R) where
  measure_univ := by
    have h := weight_pos hR hb
    rw [post, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((weight_int hR hb).div_const _)
        (hb.mono fun ω h1 => div_nonneg h1.1.le h.le), integral_div, div_self h.ne',
      ENNReal.ofReal_one]

/-- **The bound for the weighted mean of u.** -/
theorem post_gibbs (hu : Measurable u) (hU : ∀ᵐ ω ∂μ, 0 ≤ u ω ∧ u ω ≤ U) (hA : 0 < μ.real A)
    (hl : Integrable (fun ω => Real.log (R ω)) (μ.restrict A)) :
    ∫ ω, u ω ∂post μ R ≤ (∫ ω, R ω * Real.exp (u ω) ∂μ) - 1 + Real.log (1 / μ.real A) -
      (∫ ω in A, Real.log (R ω) ∂μ) / μ.real A := by
  have hp := post_prob hR hb
  have hZ := weight_pos hR hb
  have hac : post μ R ≪ μ := withDensity_absolutelyContinuous _ _
  have hU' : ∀ᵐ ω ∂post μ R, 0 ≤ u ω ∧ u ω ≤ U := hac.ae_le hU
  have iu : Integrable (fun ω => Real.exp (u ω)) (post μ R) :=
    .of_bound (Real.measurable_exp.comp hu).aestronglyMeasurable (Real.exp U) (hU'.mono fun ω h => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 h.2)
  have h1 := log_mean iu (ae_of_all _ fun ω => Real.exp_pos (u ω)) (by
    simp only [Real.log_exp]
    exact .of_bound hu.aestronglyMeasurable U (hU'.mono fun ω h => by
      rw [Real.norm_of_nonneg h.1]; exact h.2))
  simp only [Real.log_exp, probReal_univ, one_mul, div_one] at h1
  have hy : 0 < ∫ ω, Real.exp (u ω) ∂post μ R := mean_pos iu (ae_of_all _ fun ω => Real.exp_pos _)
  rw [post_integral hR hb fun ω => Real.exp (u ω)] at h1 hy
  have hY : 0 < ∫ ω, Real.exp (u ω) * R ω ∂μ := by
    have := mul_pos hy hZ
    rwa [div_mul_cancel₀ _ hZ.ne'] at this
  rw [Real.log_div hY.ne' hZ.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hY
  have e1 : ∫ ω, Real.exp (u ω) * R ω ∂μ = ∫ ω, R ω * Real.exp (u ω) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hAn : NeZero (μ.restrict A) := ⟨fun h => by
    have h3 : μ A = 0 := by rw [← Measure.restrict_apply_univ, h]; simp
    rw [measureReal_def, h3] at hA; simp at hA⟩
  have iR := weight_int hR hb
  have h3 := log_mean iR.integrableOn (ae_restrict_of_ae (hb.mono fun _ h => h.1)) hl
  have h4 := mean_pos (iR.integrableOn (s := A)) (ae_restrict_of_ae (hb.mono fun _ h => h.1))
  rw [measureReal_restrict_apply_univ] at h3
  have h5 : ∫ ω in A, R ω ∂μ ≤ ∫ ω, R ω ∂μ :=
    setIntegral_le_integral iR (hb.mono fun _ h => h.1.le)
  have h6 := Real.log_le_log h4 h5
  rw [Real.log_div h4.ne' hA.ne'] at h3
  have h7 : (∫ ω in A, Real.log (R ω) ∂μ) / μ.real A ≤
      Real.log (∫ ω in A, R ω ∂μ) - Real.log (μ.real A) := by
    rw [div_le_iff₀ hA]; linarith
  rw [Real.log_div one_ne_zero hA.ne', Real.log_one]
  linarith

end OracleCount.JumpRisk.Weights
