module

public import SquareRisk.Main
public import SquareRisk.Block.Transfer
public import SquareRisk.Block.Upper
public import SquareRisk.Facts.Slope
public import SquareRisk.Facts.Pole

/-! # The best bins for densities without a bound -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

/-- **The best bins after the data.** If f² has condition (A), then n^(2/3) times the mean of the
least loss tends to C ∫ (f |f'|)^(2/3). -/
theorem squareBest {f : ℝ → ℝ} (h : QDens f) (hA : NoGather (sq f)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) :=
  squareBest_of squareSlope squareBlock squareUpper h hA

/-- The same for a finite roughness of f² of some order p > 2/3. -/
theorem squareBest_rough {f : ℝ → ℝ} {p V : ℝ} (h : QDens f) (hp : 2/3 < p)
    (hV : RoughLE (sq f) p V) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) :=
  squareBest h (hV.graded hp).noGather

/-- An example with a pole: f(x) = (4/5) x^(-1/5) on (0,1]. -/
theorem pole_best :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss Facts.pole X ∂GeneralPilot.sampleLaw Facts.pole n) atTop
      (𝓝 (roughLimit Facts.pole)) :=
  squareBest_rough Facts.pole_dens (by norm_num) Facts.pole_rough

end OracleCount.SquareRisk
