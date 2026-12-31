module

public import BrownianRange.Smooth
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # The largest value of a Brownian path above a line

For d > 0 and a ≥ 0 the chance that B_s ≥ a + ds for some s is at most e^{-2da}. This is used for
the path seen from a time t in both directions. -/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

/-- The largest value of f(s) - ds on [0,L]. -/
def dmax (f : ℝ → ℝ) (d L : ℝ) : ℝ := sSup ((fun x => f (L*x) - d*(L*x)) '' Icc 0 1)

variable {f : ℝ → ℝ} {d L s a t T : ℝ}

theorem le_dmax (hf : Continuous f) (d : ℝ) (hs : 0 ≤ s) (hsL : s ≤ L) : f s ≤ dmax f d L + d*s := by
  have hb : BddAbove ((fun x => f (L*x) - d*(L*x)) '' Icc 0 1) :=
    (isCompact_Icc.image (by fun_prop)).bddAbove
  rcases hs.eq_or_lt with h | h
  · subst h
    have := le_csSup hb (mem_image_of_mem _ (show (0:ℝ) ∈ Icc 0 1 by simp))
    simp only [mul_zero, sub_zero] at this
    rw [mul_zero, add_zero]; exact this
  have hL := h.trans_le hsL
  have := le_csSup hb (mem_image_of_mem _ (show s/L ∈ Icc (0:ℝ) 1 from
    ⟨by positivity, (div_le_one hL).2 hsL⟩))
  simp only [mul_div_cancel₀ _ hL.ne'] at this
  rw [dmax]; linarith

theorem dmax_nonneg (hf : Continuous f) (h0 : f 0 = 0) (d : ℝ) (hL : 0 ≤ L) : 0 ≤ dmax f d L := by
  have := le_dmax hf d le_rfl hL
  rwa [h0, mul_zero, add_zero] at this

theorem dmax_attained (hf : Continuous f) (d : ℝ) (hL : 0 ≤ L) :
    ∃ s ∈ Icc 0 L, dmax f d L = f s - d*s := by
  obtain ⟨x, hx, he⟩ := (isCompact_Icc.image (f := fun x => f (L*x) - d*(L*x))
    (by fun_prop)).sSup_mem ((nonempty_Icc.2 (zero_le_one' ℝ)).image _)
  exact ⟨L*x, ⟨mul_nonneg hL hx.1, mul_le_of_le_one_right hL hx.2⟩, he.symm⟩

/-- Joint continuity in a parameter. -/
theorem dmax_continuous {γ : Type*} [TopologicalSpace γ] {F : γ → ℝ → ℝ} {l : γ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hl : Continuous l) (d : ℝ) :
    Continuous fun p => dmax (F p) d (l p) := by
  refine isCompact_Icc.continuous_sSup (f := fun p x => F p (l p*x) - d*(l p*x)) ?_
  have h1 : Continuous fun q : γ × ℝ => l q.1 * q.2 := by fun_prop
  exact (hF.comp (continuous_fst.prodMk h1)).sub (h1.const_mul d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The chance to exceed a line. -/
theorem line_tail {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (hd : 0 < d) (ha : 0 ≤ a) :
    P {ω | ∃ s : ℝ≥0, a ≤ B s ω - d*s} ≤ ENNReal.ofReal (exp (-(2*d*a))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rcases ha.eq_or_lt with h | ha
  · subst h; simp [prob_le_one]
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
  refine measure_mono fun ω ⟨s, hs⟩ => ?_
  refine lt_of_le_of_lt (Function.hittingAfter_le_of_mem (t := s) bot_le ?_)
    (WithTop.coe_lt_top s)
  simp only [mem_Ici, driftedBrownian_apply]
  linarith

theorem dmax_tail {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (hd : 0 < d) (hL : 0 ≤ L)
    {f : Ω → ℝ → ℝ} (hf : ∀ ω, Continuous (f ω))
    (he : ∀ ω, ∀ s ∈ Icc 0 L, f ω s = B s.toNNReal ω) (ha : 0 ≤ a) :
    P {ω | a ≤ dmax (f ω) d L} ≤ ENNReal.ofReal (exp (-(2*d*a))) := by
  refine (measure_mono fun ω hω => ?_).trans (line_tail hB hm hc h0 hd ha)
  obtain ⟨s, hs, h⟩ := dmax_attained (hf ω) d hL
  refine ⟨s.toNNReal, ?_⟩
  rw [← he ω s hs, Real.coe_toNNReal _ hs.1, ← h]
  exact hω

/-! ### The path seen from a time t -/

/-- Reverse the increments up to time t, then go on with the motion. -/
theorem reverse_brownian {W : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal W P) (T : ℝ≥0) :
    IsPreBrownianReal (fun t ω => W (T-t) ω - W (max t T) ω) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ ?_ ?_
  · apply h.isGaussianProcess.of_isGaussianProcess
    intro t
    refine ⟨{T-t, max t T},
      { toFun := fun x => x ⟨T-t, by simp⟩ - x ⟨max t T, by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp; ring }, ?_⟩
    intro ω
    rfl
  · intro t
    rw [integral_sub (h.integrable_eval _) (h.integrable_eval _),
      h.integral_eval, h.integral_eval, sub_zero]
  · intro s t hst
    rw [covariance_fun_sub_fun_sub]
    · have h1 : T-t ≤ (T-s : ℝ≥0) := tsub_le_tsub_left hst _
      have h2 : T-s ≤ max t T := (tsub_le_self : T-s ≤ (T : ℝ≥0)).trans (le_max_right _ _)
      have h3 : T-t ≤ max s T := (tsub_le_self : T-t ≤ (T : ℝ≥0)).trans (le_max_right _ _)
      have h4 : max s T ≤ max t T := max_le_max hst le_rfl
      simp only [h.covariance_fun_eval, min_eq_right h1, min_eq_left h2,
        min_eq_right h3, min_eq_left h4]
      rcases le_total s T with hs|hs
      · rw [max_eq_right hs, NNReal.coe_sub hs]
        ring
      · rw [max_eq_left hs, tsub_eq_zero_of_le hs, NNReal.coe_zero]
        ring
    all_goals exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- Look back from t; σ = ±1 is a sign. -/
def look (σ t : ℝ) (W : Path) (s : ℝ) : ℝ := σ * (W (t-s) - W t)

/-- Look ahead from t. -/
def ahead (σ t : ℝ) (W : Path) (s : ℝ) : ℝ := σ * (W (t+s) - W t)

theorem sign_brownian {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal X P) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreBrownianReal (fun t ω => σ * X t ω) P := by
  rcases hσ with rfl | rfl
  · simpa using h
  · simpa [Pi.neg_def] using h.neg

theorem look_tail {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hd : 0 < d) (ha : 0 ≤ a) :
    wiener {W | a ≤ dmax (look σ t W) d t} ≤ ENNReal.ofReal (exp (-(2*d*a))) := by
  have h := sign_brownian (reverse_brownian wiener_brownian.toIsPreBrownianReal t.toNNReal) hσ
  refine dmax_tail h (fun s => ?_) (fun W => ?_) (fun W => ?_) hd ht
    (fun W => by unfold look; fun_prop) (fun W s hs => ?_) ha
  · exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  · exact continuous_const.mul ((W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_const.sub continuous_id))).sub (W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_id.max continuous_const))))
  · simp
  · have h1 : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
    simp only [look, max_eq_right h1, NNReal.coe_sub h1, Real.coe_toNNReal _ hs.1,
      Real.coe_toNNReal _ ht]

theorem ahead_tail {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hL : 0 ≤ L) (hd : 0 < d)
    (ha : 0 ≤ a) :
    wiener {W | a ≤ dmax (ahead σ t W) d L} ≤ ENNReal.ofReal (exp (-(2*d*a))) := by
  have h := sign_brownian (wiener_brownian.toIsPreBrownianReal.shift t.toNNReal) hσ
  refine dmax_tail h (fun s => ?_) (fun W => ?_) (fun W => ?_) hd hL
    (fun W => by unfold ahead; fun_prop) (fun W s hs => ?_) ha
  · exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  · exact continuous_const.mul ((W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_const.add continuous_id))).sub continuous_const)
  · simp
  · simp only [ahead, NNReal.coe_add, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht]

end OracleCount.BrownianRange
