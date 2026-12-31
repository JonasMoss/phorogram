module

public import BrownianRange.Drift
public import Penalised.ClockLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-! # The largest value of W_s - ds over all s ≥ 0

`up d W` is this value for a drift d > 0. It is an exponential variable of rate 2d. -/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian scaledPath scaledPath_ae scaledPath_map
  scaledPath_aemeasurable)

/-- The supremum of W_s - ds over s ≥ 0, with infinity allowed. -/
def upE (d : ℝ) (W : Path) : ℝ≥0∞ := ⨆ s : ℝ≥0, ENNReal.ofReal (W s - d*s)

/-- The supremum of W_s - ds over s ≥ 0. -/
def up (d : ℝ) (W : Path) : ℝ := (upE d W).toReal

variable {d d' a r s : ℝ} {W : Path}

theorem upE_meas (d : ℝ) : Measurable (upE d) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun s => Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

theorem up_meas (d : ℝ) : Measurable (up d) := (upE_meas d).ennreal_toReal

theorem up_nonneg (d : ℝ) (W : Path) : 0 ≤ up d W := ENNReal.toReal_nonneg

theorem le_up (h : upE d W ≠ ∞) (hs : 0 ≤ s) : W s - d*s ≤ up d W := by
  have h1 : ENNReal.ofReal (W s - d*s) ≤ upE d W := by
    have h2 := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (W s - d*s)) s.toNNReal
    rw [Real.coe_toNNReal _ hs] at h2
    exact h2
  exact (ENNReal.ofReal_le_iff_le_toReal h).1 h1

theorem upE_le (h : ∀ s : ℝ, 0 ≤ s → W s - d*s ≤ a) : upE d W ≤ ENNReal.ofReal a :=
  iSup_le fun s => ENNReal.ofReal_le_ofReal (h s s.2)

theorem up_le (ha : 0 ≤ a) (h : ∀ s : ℝ, 0 ≤ s → W s - d*s ≤ a) : up d W ≤ a :=
  ENNReal.toReal_le_of_le_ofReal ha (upE_le h)

theorem upE_anti (hd : d ≤ d') : upE d' W ≤ upE d W :=
  iSup_mono fun s => ENNReal.ofReal_le_ofReal (by
    have := mul_le_mul_of_nonneg_right hd s.2
    simp only [NNReal.val_eq_coe] at this
    linarith)

theorem up_anti (h : upE d W ≠ ∞) (hd : d ≤ d') : up d' W ≤ up d W :=
  ENNReal.toReal_mono h (upE_anti hd)

theorem exists_up (hr : 0 ≤ r) (h : r < up d W) : ∃ s : ℝ≥0, r < W s - d*s := by
  by_contra! hc
  exact h.not_ge (up_le hr fun s hs => by simpa only [Real.coe_toNNReal _ hs] using hc s.toNNReal)

/-! ### The law -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem line_eq {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (hd : 0 < d) (ha : 0 ≤ a) :
    P {ω | ∃ s : ℝ≥0, a ≤ B s ω - d*s} = ENNReal.ofReal (exp (-(2*d*a))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rcases ha.eq_or_lt with h | ha
  · subst h
    have : {ω | ∃ s : ℝ≥0, 0 ≤ B s ω - d*s} = univ := eq_univ_of_forall fun ω => ⟨0, by simp [h0]⟩
    rw [this]; simp
  refine le_antisymm (line_tail hB hm hc h0 hd ha.le) ?_
  have hf := hB.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable
  have h1 := hf.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian hc h0 (-d) ha
    (le_refl (0:ℝ))
  set S := {ω | levelPassageTime (driftedBrownian (-d) 1 B) a ω < ⊤} with hS
  have hSm : MeasurableSet S := measurableSet_lt (measurable_levelPassageTime
    (fun t => by fun_prop) (fun ω => continuous_driftedBrownian _ _ (hc ω)) a) measurable_const
  have h2 : (∫ ω, S.indicator (fun _ => (1:ℝ)) ω ∂P) = exp (-(2*d*a)) := by
    simp only [neg_zero, zero_mul, exp_zero, mul_zero, add_zero] at h1
    rw [h1, show (-d)^2 = d^2 by ring, sqrt_sq hd.le]
    ring_nf
  rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one] at h2
  rw [← h2, ofReal_measureReal]
  refine measure_mono fun ω hω => ?_
  have h3 := (levelPassageTime_spec_of_lt_top (continuous_driftedBrownian _ _ (hc ω))
    (by simp [h0, ha.le]) hω).1
  refine ⟨(levelPassageTime (driftedBrownian (-d) 1 B) a ω).untopD 0, ?_⟩
  rw [driftedBrownian_apply] at h3
  linarith

/-- The chance to reach the line a + ds. -/
theorem line_prob (hd : 0 < d) (ha : 0 ≤ a) :
    wiener {W : Path | ∃ s : ℝ≥0, a ≤ W s - d*s} = ENNReal.ofReal (exp (-(2*d*a))) := by
  rw [← line_eq (wiener_brownian.toIsPreBrownianReal.shift 0) (fun t => ?_) (fun W => ?_)
    (fun W => ?_) hd ha]
  · refine measure_congr ?_
    filter_upwards [start_zero] with W hW
    refine exists_congr fun s => ?_
    simp [hW]
  · exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  · exact (W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_const.add continuous_id))).sub continuous_const
  · simp

private theorem exp_tendsto (c : ℝ) (r : ℝ) :
    Tendsto (fun a => ENNReal.ofReal (exp (-(c*a)))) (𝓝 r) (𝓝 (ENNReal.ofReal (exp (-(c*r))))) :=
  (ENNReal.continuous_ofReal.comp (show Continuous fun a : ℝ => exp (-(c*a)) by fun_prop)).tendsto r

theorem upE_finite (hd : 0 < d) : ∀ᵐ W : Path ∂wiener, upE d W ≠ ∞ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ge_of_tendsto (x := atTop)
    (f := fun a : ℝ => ENNReal.ofReal (exp (-(2*d*a)))) ?_ ?_) zero_le
  · rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop (by positivity)
  · filter_upwards [eventually_ge_atTop 0] with a ha
    rw [← line_prob hd ha]
    refine measure_mono fun W hW => ?_
    by_contra hc
    have hc : ¬ ∃ s : ℝ≥0, a ≤ W s - d*s := hc
    push Not at hc
    have : upE d W ≤ ENNReal.ofReal a := upE_le fun s hs => by
      simpa only [Real.coe_toNNReal _ hs] using (hc s.toNNReal).le
    rw [show upE d W = ∞ from hW] at this
    exact absurd this (by simp)

/-- The upper tail. -/
theorem up_ge (hd : 0 < d) (hr : 0 ≤ r) :
    wiener {W | r ≤ up d W} ≤ ENNReal.ofReal (exp (-(2*d*r))) := by
  rcases hr.eq_or_lt with h | hr
  · subst h; simpa using prob_le_one
  refine ge_of_tendsto ((exp_tendsto (2*d) r).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] r) _) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with a ha
  rw [← line_prob hd ha.1.le]
  refine measure_mono fun W hW => ?_
  obtain ⟨s, hs⟩ := exists_up ha.1.le (ha.2.trans_le hW)
  exact ⟨s, hs.le⟩

theorem up_gt (hd : 0 < d) (hr : 0 ≤ r) :
    ENNReal.ofReal (exp (-(2*d*r))) ≤ wiener {W | r < up d W} := by
  refine le_of_tendsto ((exp_tendsto (2*d) r).mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[>] r) _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha : r < a := ha
  rw [← line_prob hd (hr.trans ha.le)]
  refine measure_mono_ae ?_
  filter_upwards [upE_finite hd] with W hW h
  obtain ⟨s, hs⟩ := h
  exact ha.trans_le (hs.trans (le_up hW s.2))

theorem up_lt (hd : 0 < d) (hr : 0 ≤ r) :
    wiener {W | up d W < r} ≤ ENNReal.ofReal (1 - exp (-(2*d*r))) := by
  have h : {W | up d W < r} ⊆ {W | r < up d W}ᶜ := fun W (hW : _ < _) => not_lt.2 hW.le
  refine (measure_mono h).trans ?_
  rw [prob_compl_eq_one_sub (measurableSet_lt measurable_const (up_meas d)),
    ENNReal.ofReal_sub _ (exp_pos _).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (up_gt hd hr) _

/-- The mean of the square. -/
theorem up_sq (hd : 0 < d) :
    ∫⁻ W, ENNReal.ofReal (up d W^2) ∂wiener ≤ ENNReal.ofReal (1/(2*d^2)) := by
  have h1 := lintegral_comp_eq_lintegral_meas_le_mul wiener (f := up d) (g := fun t => 2*t)
    (Eventually.of_forall fun W => up_nonneg d W) (up_meas d).aemeasurable
    (fun t _ => (by fun_prop : Continuous fun t : ℝ => 2*t).intervalIntegrable _ _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg two_pos.le (le_of_lt ht))
  have h2 (W : Path) : ∫ t in (0:ℝ)..up d W, 2*t = up d W^2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp only [h2] at h1
  rw [h1]
  have hI : ∫ t in Ioi (0:ℝ), exp (-(2*d*t)) * (2*t) = 1/(2*d^2) := by
    have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2*d) two_pos (by positivity)
    have h4 : ∫ t in Ioi (0:ℝ), exp (-(2*d*t)) * (2*t) =
        2 * ∫ t in Ioi (0:ℝ), t^((2:ℝ)-1) * exp (-(2*d*t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      norm_num; ring
    rw [h4, h3, Real.Gamma_two]
    norm_num [mul_pow]; ring
  rw [← hI, ofReal_integral_eq_lintegral_ofReal (not_imp_comm.1 integral_undef
    (by rw [hI]; positivity)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (mul_nonneg two_pos.le (le_of_lt ht)))]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  gcongr
  exact up_ge hd (le_of_lt ht)

/-! ### Other Brownian motions -/

/-- The path of a Brownian motion on another space. -/
abbrev copy (X : ℝ≥0 → Ω → ℝ) : Ω → Path := scaledPath X 0 1

theorem copy_mean {X : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal X P) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (copy X ω) ∂P = ∫⁻ W, F W ∂wiener := by
  rw [← scaledPath_map h le_rfl one_pos, lintegral_map' hF.aemeasurable
    (scaledPath_aemeasurable h le_rfl one_pos)]

theorem copy_eq {X : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal X P) (h0 : ∀ ω, X 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → copy X ω t = X t.toNNReal ω := by
  filter_upwards [scaledPath_ae h le_rfl one_pos] with ω hω t ht
  rw [hω t ht]; simp [h0]

end OracleCount.BrownianRange
