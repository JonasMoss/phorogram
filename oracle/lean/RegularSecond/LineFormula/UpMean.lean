module

public import RegularSecond.LineFormula.UpMain

/-! # The formula in mean, given bounds near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open LineFormula Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf

/-- A probability of order 1/n makes the crude bound harmless. -/
theorem crude_small (K : ℝ) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * (lineCount f' n / n) * (K / n) ≤ ε * lineScale f f' n := by
  have hQ := sq_pos hf
  obtain ⟨C, hC, hcube⟩ := cube_le hΩ hf
  filter_upwards [scale_facts hΩ hf (max (max 1 C) ((2 * K / ε) ^ 2 / ∫ x, f x ^ 2))]
    with n ⟨hn, hb1, hbC, hl, hγ⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  have hb1' := (le_max_left _ _).trans ((le_max_left _ _).trans hbC)
  have hbC := (le_max_right _ _).trans ((le_max_left _ _).trans hbC)
  have hl := (le_max_right _ _).trans hl
  rw [div_le_iff₀ hQ] at hl
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : b ≤ n := by
    have : C * b ≤ C * n := by
      rw [← hcu]
      calc C * b ≤ (b * b) * b := by gcongr; nlinarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC
  have hlb : 0 ≤ log b := log_nonneg hb1.le
  have k : 2 * K / ε ≤ √(∫ x, f x ^ 2) * √(log b) := by
    rw [← sqrt_mul hQ.le]; exact le_sqrt_of_sq_le (by linarith)
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  rw [lineScale, sqrt_mul hb0.le]
  rw [div_le_iff₀ hε] at k
  calc 2 * (b / n) * (K / n) = 2 * K * (b / n) / n := by ring
    _ ≤ 2 * K * 1 / n := by gcongr; rwa [div_le_one hn']
    _ ≤ √(∫ x, f x ^ 2) * √(log b) * ε * √b / n := by
        gcongr
    _ = _ := by ring

include h𝒢

/-- **The upper half in mean.** -/
theorem upper_mean_subset {𝒜 : Set (ℝ × ℝ)} (hsub : 𝒜 ⊆ 𝒢) (hne : 𝒜.Nonempty)
    (H : NearUpper 𝒜 f f') : Tendsto (fun n : ℕ =>
    ∫ X, max (((bestRisk 𝒢 f n - bestLoss 𝒜 f X) / lineScale f f' n) - lineValue 𝒢 f f' n) 0 ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨C, hC, H⟩ := value_upper_subset hΩ hf h𝒢 hsub H
  rw [Metric.tendsto_nhds]
  intro r hr
  set ε := r / (2 * (3 + C))
  have hε : 0 < ε := by positivity
  have hεr : ε * (3 + C) < r := by
    have : ε * (3 + C) = r / 2 := by simp only [ε]; field_simp
    linarith
  obtain ⟨K, hK, H⟩ := H ε hε
  filter_upwards [H, crude_small hΩ hf K hK hε, best_two hΩ hf h𝒢, scale_facts hΩ hf 1,
    value_facts hΩ hf h𝒢 one_pos] with n ⟨ξ, x1, x2, x3, h1, h2⟩ h3 h4 ⟨hn, _, _, _, hγ⟩ ⟨_, _, h5, _⟩
  have := (weak hΩ hf).isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty 𝒜 := hne.to_subtype
  set P := sampleLaw f n
  set γ := lineScale f f' n
  set U := bestRisk 𝒢 f n
  set Φ := lineValue 𝒢 f f' n
  have hU0 : 0 ≤ U := Real.iInf_nonneg fun G => integral_nonneg fun _ => loss_nonneg _ _ _ _
  let A₁ : Set (Fin n → ℝ) := toMeasurable P {X | ∃ G ∈ 𝒜, C * γ + ξ X < U - loss f G.1 G.2 X}
  let A₂ : Set (Fin n → ℝ) := toMeasurable P
    {X | ∃ G ∈ 𝒜, (Φ + ε) * γ + ξ X < U - loss f G.1 G.2 X}
  have m1 : MeasurableSet A₁ := measurableSet_toMeasurable _ _
  have m2 : MeasurableSet A₂ := measurableSet_toMeasurable _ _
  have p1 : P.real A₁ ≤ K / n := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [measure_toMeasurable]; exact h1
  have p2 : P.real A₂ ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    rw [measure_toMeasurable]; exact h2
  have i1 : Integrable (A₁.indicator fun _ => U / γ) P := (integrable_const _).indicator m1
  have i2 : Integrable (A₂.indicator fun _ => C) P := (integrable_const _).indicator m2
  have i3 : Integrable (fun X => ε + ξ X / γ) P := (integrable_const _).add (x1.div_const _)
  have i4 : Integrable (fun X => A₁.indicator (fun _ => U / γ) X + A₂.indicator (fun _ => C) X) P :=
    i1.add i2
  have hpt (X : Fin n → ℝ) : max (((bestRisk 𝒢 f n - bestLoss 𝒜 f X) / lineScale f f' n) - Φ) 0 ≤ (ε + ξ X / γ) +
      (A₁.indicator (fun _ => U / γ) X + A₂.indicator (fun _ => C) X) := by
    have a0 : 0 ≤ ξ X / γ := div_nonneg (x2 X) hγ.le
    have a1 : 0 ≤ A₁.indicator (fun _ => U / γ) X := indicator_nonneg (fun _ _ => by positivity) X
    have a2 : 0 ≤ A₂.indicator (fun _ => C) X := indicator_nonneg (fun _ _ => hC.le) X
    refine max_le ?_ (by positivity)
    change (U - bestLoss 𝒜 f X) / γ - Φ ≤ _
    have key (c : ℝ) (h : ¬ ∃ G ∈ 𝒜, c * γ + ξ X < U - loss f G.1 G.2 X) :
        (U - bestLoss 𝒜 f X) / γ ≤ c + ξ X / γ := by
      push Not at h
      have : U - (c * γ + ξ X) ≤ bestLoss 𝒜 f X := le_ciInf fun G => by linarith [h G.1 G.2]
      rw [div_le_iff₀ hγ, add_mul, div_mul_cancel₀ _ hγ.ne']; linarith
    by_cases hX : X ∈ A₁
    · rw [indicator_of_mem hX]
      have : (U - bestLoss 𝒜 f X) / γ ≤ U / γ := by
        gcongr; linarith [bestLoss_nonneg 𝒜 f X]
      linarith
    have k1 := key C fun h => hX (subset_toMeasurable _ _ h)
    by_cases hX' : X ∈ A₂
    · rw [indicator_of_mem hX']; linarith
    have k2 := key (Φ + ε) fun h => hX' (subset_toMeasurable _ _ h)
    linarith
  have h6 : ∫ X, max (((bestRisk 𝒢 f n - bestLoss 𝒜 f X) / lineScale f f' n) - Φ) 0 ∂P ≤
      (ε + (∫ X, ξ X ∂P) / γ) + (U / γ * P.real A₁ + C * P.real A₂) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (i3.add i4)
      (.of_forall hpt)).trans (le_of_eq ?_)
    have k1 := integral_add i3 i4
    have k2 := integral_add i1 i2
    have k3 := integral_add (integrable_const (μ := P) ε) (x1.div_const γ)
    simp only [Pi.add_apply] at k1 k2 k3 ⊢
    have k4 : ∫ X, ξ X / γ ∂P = (∫ X, ξ X ∂P) / γ := integral_div _ _
    rw [k1, k2, k3, k4, integral_indicator m1, integral_indicator m2, setIntegral_const,
      setIntegral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have q1 : (∫ X, ξ X ∂P) / γ ≤ ε := by rw [div_le_iff₀ hγ]; exact x3
  have q2 : U / γ * P.real A₁ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ]
    refine le_trans ?_ h3
    gcongr
  have q3 : C * P.real A₂ ≤ C * ε := by gcongr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)]
  linarith

theorem upper_mean (H : NearUpper 𝒢 f f') : Tendsto (fun n : ℕ =>
    ∫ X, max (lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) 0 ∂sampleLaw f n) atTop (𝓝 0) := by
  exact upper_mean_subset hΩ hf h𝒢 (Subset.refl _) ⟨_,nat_mem h𝒢 one_pos⟩ H

/-- **The formula**, in mean and for the expected gain. -/
theorem formula_of_near (H : NearUpper 𝒢 f f') :
    Tendsto (fun n : ℕ => ∫ X, |lineGain 𝒢 f f' X - lineValue 𝒢 f f' n| ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    Tendsto (fun n => gain 𝒢 f n / lineScale f f' n - lineValue 𝒢 f f' n) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun X : Fin n → ℝ =>
      lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) (sampleLaw f n) := by
    have := (weak hΩ hf).isProbability_sample n
    exact (((integrable_const _).sub (integrable_best hΩ hf h𝒢 n)).div_const _).sub
      (integrable_const _)
  have h1 : Tendsto (fun n : ℕ => ∫ X, |lineGain 𝒢 f f' X - lineValue 𝒢 f f' n| ∂sampleLaw f n)
      atTop (𝓝 0) := by
    have h2 := (upper_mean hΩ hf h𝒢 H).add (lower_mean hΩ hf h𝒢)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    have e (X : Fin n → ℝ) : lineValue 𝒢 f f' n - lineGain 𝒢 f f' X =
      -(lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) := by ring
    have k := integral_add (hi n).pos_part (hi n).neg_part
    simp_rw [e]
    rw [← k]
    refine integral_congr_ae (.of_forall fun X => ?_)
    change max (lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) 0 +
      max (-(lineGain 𝒢 f f' X - lineValue 𝒢 f f' n)) 0 =
        |lineGain 𝒢 f f' X - lineValue 𝒢 f f' n|
    rcases le_total 0 (lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  refine ⟨h1, squeeze_zero_norm' (.of_forall fun n => ?_) h1⟩
  have := (weak hΩ hf).isProbability_sample n
  have hb := integrable_best hΩ hf h𝒢 n
  have h : ∫ X : Fin n → ℝ, (lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) ∂sampleLaw f n =
      gain 𝒢 f n / lineScale f f' n - lineValue 𝒢 f f' n := by
    have j1 : Integrable (fun X : Fin n → ℝ => lineGain 𝒢 f f' X) (sampleLaw f n) :=
      ((integrable_const _).sub hb).div_const _
    have k1 : ∫ X : Fin n → ℝ, (lineGain 𝒢 f f' X - lineValue 𝒢 f f' n) ∂sampleLaw f n = _ :=
      integral_sub j1 (integrable_const _)
    have k2 : ∫ X : Fin n → ℝ, (bestRisk 𝒢 f n - bestLoss 𝒢 f X) ∂sampleLaw f n = _ :=
      integral_sub (integrable_const _) hb
    have k3 : ∫ X : Fin n → ℝ, lineGain 𝒢 f f' X ∂sampleLaw f n = _ := integral_div _ _
    rw [k1, k3, k2]
    simp [gain]
  rw [← h]
  exact norm_integral_le_integral_norm _

end LineH1
end OracleCount.RegularSecond
