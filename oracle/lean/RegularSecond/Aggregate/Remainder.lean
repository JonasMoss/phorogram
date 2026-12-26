module

public import RegularSecond.Aggregate.Regret

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline
/-- A nonnegative envelope with mean of order at most n⁻⁵ᐟ⁶. -/
def Remainder (f : ℝ → ℝ) (Y : Draw → ℝ) : Prop :=
  (∀ d, 0 ≤ Y d) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun X => Y ⟨n,X⟩) (sampleLaw f n) ∧
    ∫ X, Y ⟨n,X⟩ ∂sampleLaw f n ≤ C * (n:ℝ)^(-(5/6):ℝ)

variable {Y Z : Draw → ℝ}

theorem Remainder.zero : Remainder f (fun _ => 0) :=
  ⟨fun _ => le_rfl, 0, le_rfl, .of_forall fun _ => by simp⟩

theorem Remainder.add (h : Remainder f Y) (g : Remainder f Z) : Remainder f (fun d => Y d + Z d) := by
  obtain ⟨hy, A, ha, ha'⟩ := h
  obtain ⟨hz, B, hb, hb'⟩ := g
  refine ⟨fun d => add_nonneg (hy d) (hz d), A+B, add_nonneg ha hb, ?_⟩
  filter_upwards [ha', hb'] with n h1 h2
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1, add_mul]
  exact add_le_add h1.2 h2.2

theorem Remainder.scale (h : Remainder f Y) {c : ℝ} (hc : 0 ≤ c) :
    Remainder f (fun d => c * Y d) := by
  obtain ⟨hy, A, ha, ha'⟩ := h
  refine ⟨fun d => mul_nonneg hc (hy d), c*A, mul_nonneg hc ha, ?_⟩
  filter_upwards [ha'] with n h1
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1.2 hc


theorem Remainder.small (h : Remainder f Y) (hf : UnitH1 f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun X => Y ⟨n,X⟩) (sampleLaw f n) ∧
      ∫ X, Y ⟨n,X⟩ ∂sampleLaw f n ≤ ε * unitScale f f' n := by
  obtain ⟨_, C, _, hc⟩ := h
  filter_upwards [hc, eventually_ge_atTop 1,
    small_scale hf (C * (√((slopeEnergy f' / 6) ^ (1/3 : ℝ)))⁻¹) he] with n h hn hs
  exact ⟨h.1, h.2.trans (by rw [five_sixths hf.nonuniform hn, ← mul_assoc]; exact hs)⟩

theorem rare (hf : ∀ n, IsProbabilityMeasure (sampleLaw f n)) (P : Draw → Prop) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | P ⟨n,X⟩} ≤ ENNReal.ofReal (C / n)) :
    ∃ Y, Remainder f Y ∧ ∀ d, P d → 1 ≤ Y d := by
  classical
  let E := fun n => toMeasurable (sampleLaw f n) {X | P ⟨n,X⟩}
  refine ⟨fun d => (E d.n).indicator (fun _ => 1) d.X,
    ⟨fun d => indicator_nonneg (fun _ _ => zero_le_one) _, C, hc, ?_⟩, ?_⟩
  · filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have := hf n
    have hE : MeasurableSet (E n) := measurableSet_toMeasurable _ _
    refine ⟨(integrable_const _).indicator hE, ?_⟩
    simp only [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, E, measure_toMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hn).trans ?_
    rw [div_eq_mul_inv, ← rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (by norm_num)) hc
  · intro d hd
    exact (indicator_of_mem (show d.X ∈ E d.n from subset_toMeasurable _ _ hd) (fun _ => (1:ℝ))).ge

end OracleCount.RegularSecond.Aggregate
