module

public import TwoNormal.PinSRelief
public import TwoNormal.PinCalculus2
import Mathlib.Tactic

/-!
# The bump raises the variance by a fixed amount

The two moments `pinFirst` and `pinSecond` are continuous in the threshold. So the gain in the
variance has a positive minimum over thresholds away from 0 (`pin_gap`). The threshold `√relief / 2`
is away from 0 with a fixed probability. This gives the fixed gain for large `n` (`pin_strict`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw)

/-- An integral over `(0,a)` is continuous in `a`. -/
theorem continuous_upto {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun a => ∫ x in Ioo 0 a, f x := by
  have h := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hf.intervalIntegrable a b) 0
  have e : (fun a => ∫ x in Ioo 0 a, f x) = fun a => ∫ x in (0 : ℝ)..max 0 a, f x := by
    funext a
    rw [intervalIntegral.integral_of_le (le_max_left _ _), integral_Ioc_eq_integral_Ioo]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_left ha, Ioo_eq_empty_of_le ha, Ioo_self]
    · rw [max_eq_right ha]
  rw [e]
  exact h.comp (continuous_const.max continuous_id)

theorem continuous_midDensity : Continuous midDensity := by unfold midDensity; fun_prop

theorem continuous_pinFirst : Continuous pinFirst := by
  rw [funext pinFirst_eq]
  exact continuous_const.add
    ((continuous_upto (continuous_gainMean.mul continuous_midDensity)).const_mul 2)

theorem continuous_pinSecond : Continuous pinSecond := by
  rw [funext pinSecond_eq]
  exact continuous_const.add
    ((continuous_upto (continuous_gainSecond.mul continuous_midDensity)).const_mul 2)

/-- **The gain is bounded below for thresholds away from 0.** -/
theorem pin_gap {a : ℝ} (b : ℝ) (ha : 0 < a) : ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc a b,
    2 - Real.pi / 2 + η ≤ pinSecond t - pinFirst t ^ 2 := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨t₀, h0, h1⟩ := isCompact_Icc.exists_isMinOn h
    (continuous_pinSecond.sub (continuous_pinFirst.pow 2)).continuousOn
  refine ⟨_, sub_pos.2 (pin_variance (ha.trans_le h0.1)), fun t ht => ?_⟩
  have : pinSecond t₀ - pinFirst t₀ ^ 2 ≤ pinSecond t - pinFirst t ^ 2 := h1 ht
  linarith

/-- A random threshold: the gain of the variance is at least the gain `η` on an event times the
probability of this event. -/
theorem pin_variance_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → ℝ} (ha : Measurable a) {A : Set Ω} (hA : MeasurableSet A) {η : ℝ}
    (h : ∀ ω ∈ A, 2 - Real.pi / 2 + η ≤ pinSecond (a ω) - pinFirst (a ω) ^ 2) :
    2 - Real.pi / 2 + η * P.real A ≤
      ∫ ω, pinSecond (a ω) ∂P - (∫ ω, pinFirst (a ω) ∂P) ^ 2 := by
  have m1 : MemLp (fun ω => pinFirst (a ω)) 2 P :=
    MemLp.of_bound (pinFirst_mono.measurable.comp ha).aestronglyMeasurable (√Real.pi)
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pinFirst_bounds _).1]; exact (pinFirst_bounds _).2)
  have i2 : Integrable (fun ω => pinSecond (a ω)) P :=
    Integrable.of_bound (pinSecond_mono.measurable.comp ha).aestronglyMeasurable
      (2 + Real.pi / 2) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pinSecond_bounds _).1]; exact (pinSecond_bounds _).2)
  have hv := variance_nonneg (fun ω => pinFirst (a ω)) P
  rw [variance_eq_sub m1] at hv
  have iA : Integrable (A.indicator fun _ => η) P := (integrable_const η).indicator hA
  have h1 : ∫ ω, (2 - Real.pi / 2 + A.indicator (fun _ => η) ω) ∂P ≤
      ∫ ω, (pinSecond (a ω) - pinFirst (a ω) ^ 2) ∂P := by
    refine integral_mono ((integrable_const _).add iA) (i2.sub m1.integrable_sq) fun ω => ?_
    by_cases hω : ω ∈ A
    · simpa [hω] using h ω hω
    · simpa [hω] using pin_variance_ge (a ω)
  rw [integral_add (integrable_const _) iA, integral_indicator_const _ hA,
    integral_sub i2 m1.integrable_sq] at h1
  simp only [Pi.pow_apply, integral_const, probReal_univ, smul_eq_mul] at h1 hv
  linarith

/-- **The bump raises the variance by a fixed amount**, for all large `n`. -/
theorem pin_strict : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, 2 - Real.pi / 2 + η ≤
    ∫ Y, pinSecond (√(relief n 1 Y) / 2) ∂iidLaw (flatLaw n 1) n -
      (∫ Y, pinFirst (√(relief n 1 Y) / 2) ∂iidLaw (flatLaw n 1) n) ^ 2 := by
  obtain ⟨c, c0, hc⟩ := relief_large
  obtain ⟨η, h0, h1⟩ := pin_gap (a := √c / 2) (1 / 2) (by positivity)
  refine ⟨η * c, by positivity, ?_⟩
  filter_upwards [hc, zoned_eventually one_pos le_rfl] with n h2 hz
  have := flatLaw_prob hz
  have hm : Measurable (relief n 1 : (Fin n → ℝ) → ℝ) := measurable_relief n 1
  have h3 := pin_variance_event (iidLaw (flatLaw n 1) n) (a := fun Y => √(relief n 1 Y) / 2)
    (hm.sqrt.div_const 2) (A := {Y | c ≤ relief n 1 Y}) (measurableSet_le measurable_const hm)
    (η := η) fun Y hY => h1 _ ⟨by gcongr; exact hY, by
      gcongr; exact Real.sqrt_le_one.2 (relief_mem n 1 Y).2⟩
  have := mul_le_mul_of_nonneg_left h2 h0.le
  linarith

end TwoNormal
