module

public import RegularSecond.Aggregate.FrozenLine

/-! # Comparing the anchored selector with continuous hindsight -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

variable {Ω : Set ℝ} {f f' : ℝ → ℝ}

variable {𝒢 : Set (ℝ × ℝ)} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  (hs : HalfSmooth Ω f') (hG : 𝒢 ∈ lineFamilies Ω)

include hΩ hf hs hG

private theorem risk_centered :
    Tendsto (fun n => (bestRisk 𝒢 f n - 3 / 2 * (lineCount f' n / n)) /
      lineScale f f' n) atTop (𝓝 0) := by
  obtain ⟨W, _, hw⟩ := hf.best_half hΩ hG hs
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hw, hf.err_small hΩ W (half_pos he), hf.scale_facts hΩ 1]
    with n h1 h2 ⟨_, _, _, _, hp⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact (h1.trans h2).trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)

/-- Changing the deterministic risk benchmark costs no leading gain. -/
theorem frozen_line_family_gain :
    Tendsto (fun n => (bestRisk 𝒢 f n -
      ∫ X, lossAt f (frozenLinePick hΩ X) X ∂sampleLaw f n) / lineScale f f' n)
      atTop (𝓝 1) := by
  have hI : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  have ht := ((risk_centered hΩ hf hs hG).sub (risk_centered hΩ hf hs hI)).add
    (frozen_line_gain hΩ hf hs)
  rw [sub_zero, zero_add] at ht
  exact ht.congr fun n => by ring

/-- All positive widths on either domain, with arbitrary origins on ℝ
when the family is freeGrids. The extra moment enters through hindsight. -/
theorem frozen_line_family_regret (hm : LogMoment f (1/4)) :
    Tendsto (fun n => (∫ X, lossAt f (frozenLinePick hΩ X) X - bestLoss 𝒢 f X
      ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) := by
  have ht := (hindsight_line Ω hΩ f f' hf hs 𝒢 hG (Or.inl hm)).sub
    (frozen_line_family_gain hΩ hf hs hG)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [empirical_line_bound hΩ hf hs lineMultipliers_nonempty
    (lineKernels_valid hΩ) one_pos] with n hn
  dsimp only [gain, frozenLinePick]
  rw [integral_sub hn.1 (hf.integrable_best hΩ hG n)]
  ring

end OracleCount.RegularSecond.Aggregate
