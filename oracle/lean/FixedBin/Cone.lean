module

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import HaarRisk.KnotPassage
import Penalised.ClockLaw
import Mathlib.Tactic

/-! Brownian estimates for oracle/note/fixed-bin/README.md, “Proof order and local tools”.
Two-sided linear envelopes and a one-sided improvement, uniformly in clock and scale. -/

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Use a single exceptional set for all times, including the uncountable
crossing events. First passage needs continuity and a zero start everywhere. -/
private theorem version (h : IsBrownianReal W μ) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsPreBrownianReal V μ ∧ (∀ t, Measurable (V t)) ∧
      (∀ ω, Continuous (V · ω)) ∧ (∀ ω, V 0 ω = 0) ∧ ∀ᵐ ω ∂μ, ∀ t, V t ω = W t ω := by
  have hm := Penalised.Local.scaledPath_aemeasurable h le_rfl (one_pos : (0:ℝ) < 1)
  let X := hm.mk _
  let V (t : ℝ≥0) (ω : Ω) := X ω t - X ω 0
  have he : ∀ᵐ ω ∂μ, ∀ t, V t ω = W t ω := by
    filter_upwards [hm.ae_eq_mk, Penalised.Local.scaledPath_ae h le_rfl one_pos,
      h.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hw ht hz t
    have hX (u : ℝ≥0) : X ω u = W u ω := by
      unfold X
      rw [← hw]
      simpa [hz] using ht u u.coe_nonneg
    simp only [V, hX, show X ω 0 = 0 by simpa [hz] using hX 0, sub_zero]
  refine ⟨V, h.toIsPreBrownianReal.congr fun t => he.mono fun ω hω => (hω t).symm,
    fun t => ?_, fun ω => ?_, fun ω => by simp [V], he⟩
  · exact ((ContinuousMap.measurable_eval (t : ℝ)).comp hm.measurable_mk).sub
      ((ContinuousMap.measurable_eval (0 : ℝ)).comp hm.measurable_mk)
  exact ((X ω).continuous.comp NNReal.continuous_coe).sub continuous_const

/-- The intervals [s-u, max s u] are nested and have length u. This extends
the backward increments to the entire half-line without enlarging the space. -/
private theorem backward [IsProbabilityMeasure μ] (h : IsBrownianReal W μ) (s : ℝ≥0) :
    IsBrownianReal (fun u ω => W (max s u) ω - W (s-u) ω) μ := by
  refine ⟨?_, ?_⟩
  · have hw := h.toIsPreBrownianReal
    refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun u => ?_) (fun u v huv => ?_)
    · apply hw.isGaussianProcess.of_isGaussianProcess
      intro u
      exact ⟨{max s u, s-u},
        { toFun x := x ⟨max s u, by simp⟩ - x ⟨s-u, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, fun ω => rfl⟩
    · rw [integral_sub (hw.integrable_eval _) (hw.integrable_eval _),
        hw.integral_eval, hw.integral_eval, sub_zero]
    have hle (x y : ℝ≥0) : s-x ≤ max s y := tsub_le_self.trans (le_max_left _ _)
    rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
      hw.covariance_eval, hw.covariance_eval, hw.covariance_eval, hw.covariance_eval,
      min_eq_left (max_le_max_left s huv), min_eq_right (hle v u), min_eq_left (hle u v),
      min_eq_right (tsub_le_tsub_left huv s), NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_sub_def]
    · rcases le_total s u with hsu | hus
      · rw [max_eq_right (show (s:ℝ) ≤ u from hsu),
          max_eq_right (sub_nonpos.mpr (show (s:ℝ) ≤ u from hsu))]
        ring
      · rw [max_eq_left (show (u:ℝ) ≤ s from hus),
          max_eq_left (sub_nonneg.mpr (show (u:ℝ) ≤ s from hus))]
        ring
    all_goals first | exact (hw.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
                    | exact hw.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  filter_upwards [h.cont] with ω hc
  exact (hc.comp (continuous_const.max continuous_id)).sub
    (hc.comp (continuous_const.sub continuous_id))

variable [IsProbabilityMeasure μ]

private theorem upper (h : IsBrownianReal W μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℝ≥0, a + b*t < W t ω} ≤ exp (-2*a*b) := by
  obtain ⟨V, hv, hm, hc, hz, he⟩ := version h
  let X := driftedBrownian (-b) 1 V
  have hx (ω) : Continuous (X · ω) := continuous_driftedBrownian (-b) 1 (hc ω)
  have ht := measurable_levelPassageTime (measurable_driftedBrownian (-b) 1 hm) hx a
  have hf := hv.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable
  have hi := hf.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hc hz (-b) ha (le_refl (0:ℝ))
  simp only [neg_zero, zero_mul, exp_zero, mul_zero, add_zero, neg_sq, sqrt_sq_eq_abs,
    abs_of_pos hb] at hi
  rw [integral_indicator_const (1:ℝ) (measurableSet_lt ht measurable_const),
    smul_eq_mul, mul_one, show a*(-b-b) = -2*a*b by ring] at hi
  rw [← hi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [he] with ω hw hω
  obtain ⟨t, ht'⟩ := hω
  have hxt : a ≤ X t ω := by
    rw [show X = driftedBrownian (-b) 1 V from rfl, driftedBrownian_apply, hw]
    linarith
  exact ((levelPassageTime_le_iff_le_processRunningMax (hx ω) t a).mpr
    (hxt.trans (le_processRunningMax_of_mem_Icc (hx ω) ⟨bot_le, le_rfl⟩))).trans_lt
      (WithTop.coe_lt_top _)

private theorem absolute (h : IsBrownianReal W μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℝ≥0, a + b*t < |W t ω|} ≤ 2 * exp (-2*a*b) := by
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (upper h ha hb) (upper h.neg ha hb)))
  rintro ω ⟨t, ht⟩
  exact (lt_abs.mp ht).imp (fun h' => ⟨t, h'⟩) (fun h' => ⟨t, h'⟩)

private theorem increments (h : IsBrownianReal W μ) (s : ℝ≥0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    μ.real {ω | ∃ t : ℝ≥0, a + b*|(t:ℝ)-(s:ℝ)| < |W t ω - W s ω|} ≤
      4 * exp (-2*a*b) := by
  rw [show (4:ℝ) * exp (-2*a*b) = 2 * exp (-2*a*b) + 2 * exp (-2*a*b) by ring]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (absolute (h.shift s) ha hb) (absolute (backward h s) ha hb)))
  rintro ω ⟨t, ht⟩
  rcases le_total s t with hst | hts
  · left
    refine ⟨t-s, ?_⟩
    rw [NNReal.coe_sub hst, add_tsub_cancel_of_le hst]
    rwa [abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))] at ht
  · right
    refine ⟨s-t, ?_⟩
    rw [NNReal.coe_sub hts, max_eq_left tsub_le_self, tsub_tsub_cancel_of_le hts, abs_sub_comm]
    rwa [abs_sub_comm (t:ℝ), abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ s from hts))] at ht

/-- A two-sided envelope at any deterministic center and scale.
The slope can be chosen after fixing an arbitrarily small intercept. -/
theorem cone {ε a : ℝ} (he : 0 < ε) (ha : 0 < a) :
    ∃ L > (0:ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W μ → ∀ s : ℝ≥0, ∀ r : ℝ, 0 < r →
      μ.real {ω | ∃ t : ℝ≥0, √r * (a + L * (|(t:ℝ)-(s:ℝ)| / r)) < |W t ω - W s ω|} ≤ ε := by
  let L := max 1 (-log (ε/4) / (2*a))
  have hL : 0 < L := lt_max_of_lt_left one_pos
  have hE : 4 * exp (-2*a*L) ≤ ε := by
    have hm : -log (ε/4) ≤ L * (2*a) :=
      (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    have := exp_le_exp.mpr (show -2*a*L ≤ log (ε/4) by linarith)
    rw [exp_log (by positivity)] at this
    linarith
  refine ⟨L, hL, ?_⟩
  intro Ω _ μ _ W h s r hr
  have hI := increments h s (show 0 < √r*a by positivity) (show 0 < √r*L/r by positivity)
  rw [show -2 * (√r*a) * (√r*L/r) = -2*a*L by
    field_simp
    rw [Real.sq_sqrt hr.le]] at hI
  refine le_trans (measureReal_mono ?_) (hI.trans hE)
  rintro ω ⟨t, ht⟩
  refine ⟨t, ?_⟩
  convert ht using 1
  ring

/-- A negative increment beats a line on the right of the center with
probability at least 1-ε when the standardized intercept is small. -/
theorem dip {ε b : ℝ} (he : 0 < ε) (hb : 0 < b) :
    ∃ z > (0:ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W μ → ∀ s : ℝ≥0, ∀ r : ℝ, 0 < r →
      μ.real {ω | ∀ u : ℝ≥0, (u:ℝ) ≤ 1 →
        W s ω - W (s + r.toNNReal*u) ω ≤ √r * (z + b*(u:ℝ))} ≤ ε := by
  let C := 2*(b + √(b^2+2))/(1-exp (-(1:ℝ)))
  have hp : 0 < 1-exp (-(1:ℝ)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hC : 0 < C := div_pos (by positivity) hp
  let z := ε / C
  have hz : 0 < z := div_pos he hC
  refine ⟨z, hz, ?_⟩
  intro Ω _ μ _ W h s r hr
  have hy := (h.shift s).neg.smul (Real.toNNReal_pos.mpr hr).ne'
  obtain ⟨V, hv, hm, hc, h0, heq⟩ := version hy
  have hI := Knot.ListGap.passage hv hm hc h0 (zero_lt_one : (0:ℝ) < 1) hz b
  refine le_trans ?_ (hI.trans (show C*z ≤ ε from (mul_div_cancel₀ ε hC.ne').le))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [heq] with ω hw hω u hu
  rw [hw u]
  simp only [Real.coe_toNNReal _ hr.le, Pi.neg_apply, neg_sub]
  rw [sub_le_iff_le_add, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hr)]
  exact hω u hu

end OracleCount.FixedBin
