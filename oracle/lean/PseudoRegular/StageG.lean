module

public import PseudoRegular.PhaseSharp
public import PseudoRegular.RoughScan
public import PseudoRegular.SmallStarts
public import PseudoRegular.FineBoxes
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open BudgetPilot (Rule)

/-- Uniform long-window moment bound at the sharp envelope. -/
theorem long_scan : LongScan :=
  longScan_of_probability scan_moment (scanProbability_of_near scan_moment near_scan)

theorem window_excess : WindowExcess := long_scan.scan.excess

/-- Sharp large-price asymptotic for the universal run model. -/
theorem large_price : LargePrice := largePrice_of_window_excess window_excess

theorem priceU_log_limit :
    Tendsto (fun t => t / log t * (regularK - priceU t)) atTop (𝓝 (binRate/2)) :=
  large_price

variable {f T : ℝ → ℝ}

/-- Exact small-budget saving for a nonconstant density. -/
theorem small_budget_saving (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (limitingC f-capG f l)/√(binRate*smallB f*l*log (1/l)))
      (𝓝[>] 0) (𝓝 1) :=
  small_saving large_price h hne

theorem Maximizes.small_budget_price (hm : Maximizes f T) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => T l / √(binRate*smallB f*log (1/l)/l)) (𝓝[>] 0) (𝓝 (1/2)) :=
  hm.price_limit large_price h hne

theorem Maximizes.small_budget_placement (hm : Maximizes f T) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => ∫ x, |startDens f (T l) x / l - smallWeight f x / smallB f| ∂unitVol)
      (𝓝[>] 0) (𝓝 0) :=
  hm.placement large_price h hne

/-- The sample size tends to infinity at each fixed ratio first. -/
theorem small_budget_starts {f T : ℝ → ℝ} (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hm : Maximizes f T)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ (B : Rule) (K : ℕ → ℕ), Placed B f K (T l) →
    (∀ᶠ n in atTop, Integrable (fun X => |(startsIn u v (B n (K n) X):ℝ)/scale n -
      ∫ x in u..v, startDens f (T l) x|) (sampleLaw f n)) →
    ∀ᶠ n : ℕ in atTop, (∫ X, |(startsIn u v (B n (K n) X):ℝ)/scale n/l -
      (∫ x in Ico u v, smallWeight f x / smallB f ∂unitVol)| ∂sampleLaw f n) < ε :=
  small_starts large_price h hne hm hu huv hv he

end OracleCount.PseudoRegular
