module

public import StringSlope.Sharp
public import StringSlope.Choice
public import SlopeRule.Choice
import Mathlib.Tactic

/-! # One measurable rule from the taut string

`adaptive_string`: for every radius r/√n, every z ≥ 0 and all windows k n that satisfy the two
conditions there is one measurable rule, which does not know the density. It takes the slope of the
taut string of the sample, guards it with the cosine slope, bounds the bins by `dataWidth` and
minimizes the criterion. Its risk has the oracle's constant for every density in H¹[0,1].
`sixth_string` is the case k = n^{1/6}, rounded, with r = 1/2 and z = 1. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString SharpCount SharpRisk SlopeRule FrequencyRule

/-- For large n the radius r/√n is at least 1/(2n). -/
theorem radius_ok {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n) := by
  have h1 : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (1/(2*r)), eventually_gt_atTop 0] with n h hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  have h3 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn0.le
  refine ⟨hn, ?_⟩
  rw [div_le_iff₀ (by positivity)] at h
  rw [← mul_div_assoc, div_le_div_iff₀ hn0 hs, one_mul]
  calc √(n:ℝ) ≤ √n*(√n*(2*r)) := le_mul_of_one_le_right hs.le h
    _ = 2*r*n := by rw [← mul_assoc, h3]; ring

/-- **One measurable rule from the taut string.** -/
theorem adaptive_string {a : ℝ} (ha : 1 ≤ a) {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) {k : ℕ → ℕ}
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, Measurable fun p : (Fin n → ℝ) × ℝ => s n p.1 p.2) ∧
      (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
        IsStringSlope X (r/√n) (k n) z (s n X)) ∧
      (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
        SlopeFit X (dataWidth a X (guard X (s n X))) (guard X (s n X)) (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (limitRisk f)) := by
  have key (n : ℕ) : ∃ g : (Fin n → ℝ) → ℝ → ℝ,
      Measurable (fun p : (Fin n → ℝ) × ℝ => g p.1 p.2) ∧ (∀ X, MemLp (g X) 2 unitVol) ∧
      (0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n) → ∀ X, TautString.Good X →
        IsStringSlope X (r/√n) (k n) z (g X)) := by
    by_cases h : 0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n)
    · obtain ⟨g, h1, h2, h3⟩ := exists_measurable_slope h.1 h.2 (k n) z
      exact ⟨g, h1, h2, fun _ => h3⟩
    · exact ⟨fun _ _ => 0, measurable_const, fun _ => MemLp.zero, fun h' => absurd h' h⟩
  choose s hs hL hS using key
  have hS' : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
      IsStringSlope X (r/√n) (k n) z (s n X) := (radius_ok hr).mono fun n hn => hS n hn
  obtain ⟨B, hB, hf⟩ := guarded_rule ha hs hL hτ0 hτ
  refine ⟨s, B, hs, hS', hB, fun f h => ⟨(hf f h).1, (hf f h).2 fun η hη => ?_⟩⟩
  refine string_slope_consistent h hz hr hk1 hk2 (hS'.mono fun n hn => ?_) hη
  filter_upwards [sample_regular h n] with X hX
  exact hn X ⟨reg_injective hX.1, hX.1.mem⟩

/-- The rule with the settings of the simulation: r = 1/2, z = 1 and k = n^{1/6}, rounded. With
a = 12 the bound on the bins is that of the simulation for n < 2^48 (`dataWidth_small`). -/
theorem sixth_string {a : ℝ} (ha : 1 ≤ a) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
    (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
      IsStringSlope X (1/2/√n) (sixth n) 1 (s n X)) ∧
    (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
      SlopeFit X (dataWidth a X (guard X (s n X))) (guard X (s n X)) (1/((n:ℝ)+1)) (B n X)) ∧
    ∀ f : ℝ → ℝ, H1Density f →
      (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    calc (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1)) ≤ (n:ℝ)^(2/3:ℝ) * (1/(n:ℝ)) := by gcongr; linarith
      _ = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  obtain ⟨s, B, -, h⟩ := adaptive_string ha (r := 1/2) (z := 1) (by norm_num) zero_le_one window_ok.1
    window_ok.2 (τ := fun n => 1/((n:ℝ)+1)) (fun n => by positivity) hτ
  exact ⟨s, B, h⟩

end OracleCount.StringSlope
