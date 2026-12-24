module

public import FrequencyRule.FreeMain
public import FrequencyRule.Rule

/-! # Rules without a bound on the bins

`free_sharp`: measurable minimizers of the penalized criterion over all partitions, for which the
iterated limit of the scaled risk (n → ∞, then β → ∞, then Λ → ∞) is the limit of the oracle risk.
`free_cv_sharp`: the same with the number of frequencies from the data, where only Λ → ∞ is left. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {Λ τ : ℝ}

theorem short_one {B : Bins} : Short 1 B ↔ FreePartition B :=
  ⟨fun h => h.1, fun h => ⟨h, fun e he => by
    obtain ⟨h0, -, h1⟩ := h.proper e he; linarith⟩⟩

/-- A measurable near minimizer over all partitions. -/
theorem exists_free_fit (hΛ : 1 ≤ Λ) (hτ : 0 < τ) (n m : ℕ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, FreeFit X m Λ τ (B X) := by
  obtain ⟨B, h1, h2⟩ := exists_fit one_pos
    ⟨_, short_one.mpr (evenBins_short one_pos).1⟩ hΛ hτ n m
  exact ⟨B, h1, fun X => ⟨(h2 X).1.1, fun C hC => (h2 X).2 C (short_one.mpr hC)⟩⟩

theorem CountableRule.measurable_loss {B : (Fin n → ℝ) → Bins} (hB : CountableRule B)
    (h : H1Density f) : Measurable fun X => histLoss f X (B X) :=
  hB.measurable_comp (measurable_histLoss_fixed (by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this))

/-- The risk of a rule between the limit of the oracle and a bound for all fits. -/
theorem risk_between (h : H1Density f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, Measurable fun X => histLoss f X (B n X)) (hB : ∀ n X, FreePartition (B n X))
    {U : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c : ℝ} (h1 : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n))
    (h2 : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ c)
    (h3 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤ U n X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
      limitRisk f - η ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n ≤ c := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have hl : limitRisk f - η < limitRisk f := by linarith
  filter_upwards [h1, h2, h3, (oracle_tendsto h).eventually_const_lt hl, eventually_ge_atTop 1]
    with n h1 h2 h3 h4 hn
  have hi : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
    h1.mono' (hm n).aestronglyMeasurable (h3.mono fun X hX => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
  refine ⟨hi, h4.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),
    (mul_le_mul_of_nonneg_left (integral_mono_ae hi h1 h3) (by positivity)).trans h2⟩
  exact integral_mono (hC n hn).1 hi fun X => oracleLoss_le f X (hB n X)

/-- **The penalized histogram over all partitions.** The rule B β Λ n does not depend on f and
minimizes, up to τ n and over all partitions of [0,1], the penalized criterion with
m = ⌊n^{1/3}/β⌋ frequencies and weight Λ. For every H¹ density f its scaled risk is within η of the
limit of the oracle risk for all large n, if β is large, how large depends on Λ, and Λ is large. -/
theorem free_sharp {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ℝ → ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ β Λ, 1 ≤ Λ → ∀ n X, FreeFit X (fixedFreq β n) Λ (τ n) (B β Λ n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ β Λ n, Measurable fun X => histLoss f X (B β Λ n X)) ∧
        ∀ η : ℝ, 0 < η → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ, Λ₀ ≤ Λ → ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β, β₀ ≤ β →
          ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B β Λ n X)) (sampleLaw f n) ∧
            |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B β Λ n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
  have key (β Λ : ℝ) (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧
      (1 ≤ Λ → ∀ X, FreeFit X (fixedFreq β n) Λ (τ n) (B X)) := by
    by_cases hΛ : 1 ≤ Λ
    · obtain ⟨B, h1, h2⟩ := exists_free_fit hΛ (hτ0 n) n (fixedFreq β n)
      exact ⟨B, h1, fun _ => h2⟩
    · refine ⟨fun _ => ∅, ⟨(countable_singleton ∅).mono ?_, fun b => .const _⟩, fun h => (hΛ h).elim⟩
      rintro _ ⟨X, rfl⟩; rfl
  choose B hR hB using key
  refine ⟨B, fun β Λ hΛ n X => hB β Λ n hΛ X, fun f h =>
    ⟨fun β Λ n => CountableRule.measurable_loss (hR β Λ n) h, fun η hη => ?_⟩⟩
  obtain ⟨Λ₀, h8, H⟩ := free_fits h hη
  refine ⟨Λ₀, by linarith, fun Λ hΛ => ?_⟩
  obtain ⟨β₀, hβ₀, H⟩ := H Λ hΛ
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  obtain ⟨U, -, u1, u2, u3⟩ := H β hβ τ (fun n => (hτ0 n).le) hτ
  have hfit := fun n X => hB β Λ n (by linarith) X
  filter_upwards [risk_between h (fun n => CountableRule.measurable_loss (hR β Λ n) h)
    (fun n X => (hfit n X).1) u1 u2 (u3.mono fun n hn => hn.mono fun X hX => hX _ (hfit n X)) hη]
    with n hn
  exact ⟨hn.1, abs_le.mpr ⟨by linarith [hn.2.1], by linarith [hn.2.2]⟩⟩

/-- **The number of frequencies from the data, over all partitions.** One rule, which does not
depend on f: m = 2^{s n X} minimizes the cross-validation score of the cosine series, and B Λ n
minimizes the criterion with weight Λ up to τ n over all partitions. For every H¹ density f and
Λ ≥ 8 the scaled risk is, for all large n, at least the limit of the oracle risk minus η, and at
most (1 + 8/Λ) times this limit plus K/Λ + η, where K depends on f only. -/
theorem free_cv_sharp {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)) (B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, FreqSelect n (s n)) ∧
      (∀ Λ, 1 ≤ Λ → ∀ n X, FreeFit X (2^(s n X : ℕ)) Λ (τ n) (B Λ n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ Λ n, Measurable fun X => histLoss f X (B Λ n X)) ∧
        ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ, 8 ≤ Λ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          Integrable (fun X => histLoss f X (B Λ n X)) (sampleLaw f n) ∧
          limitRisk f - η ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B Λ n X) ∂sampleLaw f n ∧
          (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B Λ n X) ∂sampleLaw f n ≤
            (1 + 8 / Λ) * limitRisk f + K / Λ + η := by
  choose s hs hmin using fun n : ℕ => exists_cv_index
    (K := fun j : Fin (cosLevels n) => cosKer (2^(j:ℕ))) (fun j => (cosKer_cont _).measurable) n
  have hS (n : ℕ) : FreqSelect n (s n) := ⟨hs n, hmin n⟩
  have key (Λ : ℝ) (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧
      (1 ≤ Λ → ∀ X, FreeFit X (2^(s n X : ℕ)) Λ (τ n) (B X)) := by
    by_cases hΛ : 1 ≤ Λ
    · choose b b1 b2 using fun j : Fin (cosLevels n) =>
        exists_free_fit hΛ (hτ0 n) n (2^(j:ℕ))
      exact ⟨fun X => b (s n X) X, select_rule b1 (hs n), fun _ X => b2 (s n X) X⟩
    · refine ⟨fun _ => ∅, ⟨(countable_singleton ∅).mono ?_, fun b => .const _⟩, fun h => (hΛ h).elim⟩
      rintro _ ⟨X, rfl⟩; rfl
  choose B hR hB using key
  refine ⟨s, B, hS, fun Λ hΛ n X => hB Λ n hΛ X, fun f h =>
    ⟨fun Λ n => CountableRule.measurable_loss (hR Λ n) h, ?_⟩⟩
  obtain ⟨K, hK, H⟩ := free_cv_fits h
  refine ⟨K, hK, fun Λ hΛ η hη => ?_⟩
  obtain ⟨U, -, u1, u2, u3⟩ := H Λ hΛ η hη s hS τ (fun n => (hτ0 n).le) hτ
  have hfit := fun n X => hB Λ n (by linarith) X
  exact risk_between h (fun n => CountableRule.measurable_loss (hR Λ n) h)
    (fun n X => (hfit n X).1) u1 u2 (u3.mono fun n hn => hn.mono fun X hX => hX _ (hfit n X)) hη

end OracleCount.FrequencyRule
