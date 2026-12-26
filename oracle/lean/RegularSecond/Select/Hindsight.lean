module

public import RegularSecond.Select.Least

/-! # The value of hindsight, from the noise statement -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem Likely.real_lt {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Likely f P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (sampleLaw f n).real {X | ¬ P n X} < ε := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact this.eventually_lt_const (by simpa using hε)

/-- **Upper bound in expectation.** -/
theorem unitGain_upper (hN : NoiseFacts) (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, floorRisk f' n - ∫ X, least f X ∂sampleLaw f n ≤
      (1 + ε) * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨c, B, C, D, hc, hC, hD, hP, hL⟩ := loss_everywhere (hN f f' hf).1 hf
  filter_upwards [(loss_upper hN hf hδ).real_lt (show 0 < ε / 3 / D by positivity), hP, hL,
    unitScale_pos hf.toUnitH1, small_scale hf.toUnitH1 (3 / 2 * C) hδ, eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop (max 1 (slopeEnergy f'))]
    with n e1 e2 e3 hγ e4 e5 e6
  have hp := hf.isProbability_sample n
  have hn : (0:ℝ) < n := by exact_mod_cast e5
  have hcube := bestCount_cube hA n
  have hfl : floorRisk f' n = 3 / 2 * bestCount f' n / n := rfl
  have hM1 := (le_max_left _ _).trans e6
  have hM2 := (le_max_right _ _).trans e6
  set M := bestCount f' n
  set γ := unitScale f f' n
  set P := sampleLaw f n
  have hmeas := measurable_least hf.toUnitH1 n
  let S₁ : Set (Fin n → ℝ) := {X | least f X < floorRisk f' n - (1 + ε / 3) * γ}
  let S₂ : Set (Fin n → ℝ) := {X | least f X < floorRisk f' n - D * γ}
  have m1 : MeasurableSet S₁ := measurableSet_lt hmeas measurable_const
  have m2 : MeasurableSet S₂ := measurableSet_lt hmeas measurable_const
  have hfl0 : 0 ≤ floorRisk f' n := by rw [hfl]; positivity
  have i1 : Integrable (S₁.indicator fun _ => D * γ) P := (integrable_const _).indicator m1
  have i2 : Integrable (S₂.indicator fun _ => floorRisk f' n) P := (integrable_const _).indicator m2
  have hpt (X : Fin n → ℝ) : floorRisk f' n - least f X ≤ (1 + ε / 3) * γ +
      S₁.indicator (fun _ => D * γ) X + S₂.indicator (fun _ => floorRisk f' n) X := by
    have k0 := least_nonneg f X
    have k1 : 0 ≤ S₁.indicator (fun _ => D * γ) X := indicator_nonneg (fun _ _ => by positivity) X
    have k2 : 0 ≤ S₂.indicator (fun _ => floorRisk f' n) X := indicator_nonneg (fun _ _ => hfl0) X
    have k3 : 0 ≤ (1 + ε / 3) * γ := by positivity
    by_cases h2 : X ∈ S₂
    · rw [indicator_of_mem h2]; linarith
    by_cases h1 : X ∈ S₁
    · rw [indicator_of_mem h1]
      have : floorRisk f' n - D * γ ≤ least f X := not_lt.mp h2
      linarith
    · have : floorRisk f' n - (1 + ε / 3) * γ ≤ least f X := not_lt.mp h1
      linarith
  have hint : floorRisk f' n - ∫ X, least f X ∂P ≤
      (1 + ε / 3) * γ + P.real S₁ * (D * γ) + P.real S₂ * floorRisk f' n := by
    calc _ = ∫ X, (floorRisk f' n - least f X) ∂P := by
          rw [integral_sub (integrable_const _) (integrable_least hf.toUnitH1 e5)]; simp [P]
      _ ≤ ∫ X, ((1 + ε / 3) * γ + S₁.indicator (fun _ => D * γ) X +
          S₂.indicator (fun _ => floorRisk f' n) X) ∂P :=
          integral_mono ((integrable_const _).sub (integrable_least hf.toUnitH1 e5))
            (((integrable_const _).add i1).add i2) hpt
      _ = _ := by
          have i3 : Integrable (fun X => (1 + ε / 3) * γ + S₁.indicator (fun _ => D * γ) X) P :=
            (integrable_const _).add i1
          rw [integral_add i3 i2, integral_add (integrable_const _) i1,
            integral_indicator_const _ m1, integral_indicator_const _ m2]
          simp
  have p1 : P.real S₁ ≤ ε / 3 / D := by
    refine le_trans (measureReal_mono ?_) e1.le
    intro X hX hall
    exact absurd (le_least hall) (not_le.mpr hX)
  have p2 : P.real S₂ ≤ C / n := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ e2)
    refine measure_mono_ae ?_
    filter_upwards [hf.ae_mem n] with X hX hS ht
    exact absurd (le_least fun m hm => (e3 X hX ht m hm).2) (not_le.mpr hS)
  have q1 : P.real S₁ * (D * γ) ≤ ε / 3 * γ := by
    calc _ ≤ ε / 3 / D * (D * γ) := by gcongr
      _ = _ := by field_simp
  have q2 : P.real S₂ * floorRisk f' n ≤ ε / 3 * γ := by
    refine le_trans ?_ e4
    have hM : 0 < M := by linarith
    have k1 : M ≤ n * √M := by
      have a1 : M ≤ n := by nlinarith [mul_pos hM hM, mul_pos (mul_pos hM hM) hM]
      have a2 : 1 ≤ √M := Real.one_le_sqrt.mpr hM1
      nlinarith
    calc _ ≤ C / n * (3 / 2 * M / n) := by rw [hfl]; gcongr
      _ ≤ C / n * (3 / 2 * (n * √M) / n) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **Lower bound in expectation.** The grid fixed in advance has mean excess zero, so only the
probability of the good event matters. -/
theorem gain_lower (hN : NoiseFacts) (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * unitScale f f' n ≤
      floorRisk f' n - ∫ X, least f X ∂sampleLaw f n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hδ : 0 < ε / 8 := by positivity
  have FD := (hN f f' hf).2 0 lossWeights 0 lossWeights_zero
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hE⟩ := near_error hA hC
  have hpoint : Likely f fun n X =>
      |quadPart 0 lossWeights f ⌈bestCount f' n⌉₊ X| ≤ ε / 8 * unitScale f f' n := by
    simpa only [Likely, not_le, form, zero_mul, add_zero] using FD.point _ hδ
  filter_upwards [((loss_lower hN hf hδ).and ((likely_inside hf.toUnitH1).and hpoint)).real_lt hδ, hE,
    unitScale_pos hf.toUnitH1, small_scale hf.toUnitH1 (B + 4) hδ, ceil_facts hA, eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1] with n e1 e2 hγ e3 e4 e5 e6
  have hp := hf.isProbability_sample n
  have hn : (0:ℝ) < n := by exact_mod_cast e5
  obtain ⟨c1, c2⟩ := e4
  set k := ⌈bestCount f' n⌉₊
  have hk : 0 < k := c1.pos hA e5
  set M := bestCount f' n
  set γ := unitScale f f' n
  set P := sampleLaw f n
  have R1 := (abs_le.mp (hR n k e5 hk)).2
  have R2 := e2 k c1
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have R4 : 4 / (M * n) ≤ 4 * (√M / n) := by
    have a2 : 1 ≤ √M := Real.one_le_sqrt.mpr e6
    calc _ ≤ 4 / (1 * (n:ℝ)) := by gcongr
      _ = 4 * (1 / (n:ℝ)) := by rw [one_mul, mul_one_div]
      _ ≤ _ := by gcongr
  have ek : smoothRisk f' n k = floorRisk f' n + gap f' n k := by rw [gap]; ring
  have R : riskAt f n k ≤ floorRisk f' n + ε / 8 * γ := by linarith
  -- W ≥ 0, and W ≥ (1-ε/2)γ on the good event
  let W : (Fin n → ℝ) → ℝ := fun X => lossAt f k X - least f X
  have W0 (X : Fin n → ℝ) : 0 ≤ W X := sub_nonneg.mpr (least_le f hk X)
  have iW : Integrable W P := (integrable_lossAt hf.toUnitH1 hk e5).sub (integrable_least hf.toUnitH1 e5)
  have hIW : ∫ X, W X ∂P = riskAt f n k - ∫ X, least f X ∂P :=
    integral_sub (integrable_lossAt hf.toUnitH1 hk e5) (integrable_least hf.toUnitH1 e5)
  -- the lower bound of the risk at k
  have Rl : floorRisk f' n - ε / 8 * γ ≤ riskAt f n k := by
    have := (abs_le.mp (hR n k e5 hk)).1
    have := gap_nonneg hA e5 (Nat.cast_pos.mpr hk : (0:ℝ) < k)
    have : 0 ≤ √M / n := by positivity
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall W0) iW ((1 - 3 / 8 * ε) * γ)
  have hprob : 1 - ε / 8 ≤ P.real {X | (1 - 3 / 8 * ε) * γ ≤ W X} := by
    have hmeas : MeasurableSet {X | (1 - 3 / 8 * ε) * γ ≤ W X} := by
      refine measurableSet_le measurable_const (Measurable.sub ?_ (measurable_least hf.toUnitH1 n))
      exact measurable_loss (by positivity : (0:ℝ) < 1 / (k : ℕ)) hf.memLp n
    have h1 := probReal_compl_eq_one_sub (μ := P) hmeas
    have h2 : P.real {X | (1 - 3 / 8 * ε) * γ ≤ W X}ᶜ ≤ ε / 8 := by
      refine le_trans (measureReal_mono ?_) e1.le
      intro X hX hgood
      obtain ⟨⟨m, hm, x1⟩, x2, x3⟩ := hgood
      refine hX ?_
      change _ ≤ lossAt f k X - least f X
      have x4 := least_le f hm X
      have x5 := (abs_le.mp x3).1
      rw [lossAt_split hf.toUnitH1 hk e5 x2]
      linarith
    linarith
  have h1 : (1 - 3 / 8 * ε) * γ * (1 - ε / 8) ≤ ∫ X, W X ∂P :=
    (mul_le_mul_of_nonneg_left hprob (mul_nonneg (by linarith) hγ.le)).trans hmarkov
  rw [hIW] at h1
  have h2 : (1 - 5 / 8 * ε) * γ ≤ (1 - 3 / 8 * ε) * γ * (1 - ε / 8) - ε / 8 * γ := by
    have : 0 ≤ ε * ε * γ := by positivity
    nlinarith
  have h3 : (1 - ε) * γ ≤ (1 - 5 / 8 * ε) * γ := by gcongr; linarith
  linarith

/-- **The value of hindsight**, given the noise statement. -/
theorem hindsight_unit_of_noise (hN : NoiseFacts) : HindsightUnit := by
  intro f f' hf
  refine ⟨fun n => (measurable_least hf.toUnitH1 n).aemeasurable, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < min ε 1 / 4 := by positivity
  have hδ1 : min ε 1 / 4 < 1 := by linarith [min_le_right ε 1]
  have hδ2 : min ε 1 / 4 ≤ ε / 4 := by gcongr; exact min_le_left _ _
  filter_upwards [unitGain_upper hN hf hδ, gain_lower hN hf hδ hδ1, unitRisk_near hf hδ,
    unitScale_pos hf.toUnitH1] with n h1 h2 h3 hγ
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  have hg : unitGain f n = unitRisk f n - ∫ X, least f X ∂sampleLaw f n := rfl
  set γ := unitScale f f' n
  have h6 := mul_le_mul_of_nonneg_right hδ2 hγ.le
  rw [Real.dist_eq, show unitGain f n / γ - 1 = (unitGain f n - γ) / γ by field_simp, abs_div,
    abs_of_pos hγ, div_lt_iff₀ hγ, hg, abs_lt]
  have : 0 < ε * γ := by positivity
  constructor <;> linarith

end OracleCount.RegularSecond
