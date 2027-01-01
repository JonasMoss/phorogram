module

public import SquareRisk.Best
public import SquareRisk.Facts.Cheap
public import SquareRisk.Pilot.Main

/-! # One rule for all densities whose square has a finite roughness of order p > 2/3

Written proof: `oracle/explore/square.md`, Theorem 3. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

/-- **One rule.** There is one histogram rule B, computed from the sample alone, such that
n^(2/3) times its mean loss tends to C ∫ (f |f'|)^(2/3) for every density f on [0,1] whose
square has a finite roughness of some order p > 2/3. The rule does not know f, p or V. -/
theorem square_rule : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n, CountableRule (B n)) ∧ (∀ n X, FreePartition (B n X)) ∧
    ∀ (f : ℝ → ℝ) (p V : ℝ), QDens f → 2/3 < p → RoughLE (sq f) p V →
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 (roughLimit f)) :=
  squareRule_of squareSlope squareCheap squarePilot squareBlock squareUpper

end OracleCount.SquareRisk
