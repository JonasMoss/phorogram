module
public import GridCounts.CostScaled
import Mathlib.Tactic

/-! # The two polynomial grid ranges

For oracle/notes/ratio-one-general.md, §5, (5.1). The near-tie
argument uses price zero. The comparison via prices needs the
weaker scaling uniformly over a bounded range of prices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0}
  {G b : ℕ → ℝ} {d ζ R β₀ : ℝ}

theorem reflected_cost_one (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hlip : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1)) (hb : FifthRange b)
    (hg : SampleRegime cubeTime G) (hd : d < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^d)
    (hz : 0 < ζ) (hR : 0 < R) :
    ScaledCost f b G ζ R 0 (17/5) := by
  apply (reflected_window_cost hf hp hlip hb hg (by linarith : d < 7/11) hG hz hR le_rfl).scaled hg
  exact fun _ hA => stepRate_one_grid hA hd hG (hg.fine.eventually_ge_atTop 1)

theorem reflected_cost_two (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hlip : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1)) (hb : FifthRange b)
    (hg : SampleRegime cubeTime G) (hd : d < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^d)
    (hz : 0 < ζ) (hR : 0 < R) (hβ : 0 ≤ β₀) :
    ScaledCost f b G ζ R β₀ 1 := by
  apply (reflected_window_cost hf hp hlip hb hg hd hG hz hR hβ).scaled hg
  intro A hA
  simpa only [rpow_one] using
    stepRate_two_grid hA hd hG (hg.fine.eventually_ge_atTop 1) (fun _ => β₀)

end OracleCount.GridCone
