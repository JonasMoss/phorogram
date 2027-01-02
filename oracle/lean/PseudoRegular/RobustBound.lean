module

public import PseudoRegular.ChainBase
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)

def RobustBound (μ : Measure Path) (k : ℕ) (δ L p ε : ℝ) : Prop :=
  ∀ a b : ChainRow k → ℝ, (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
    p ≤ (Measure.pi fun _ : ChainRow k => μ).real (bridgePaths a b ⁻¹' chainRobust k δ L ε)

def pinnedBound (μ : Measure Path) (k : ℕ) (δ L p ε : ℝ) : Prop :=
  ∀ a b : ChainRow k → ℝ, (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
    p ≤ (Measure.pi fun _ : ChainRow k => μ).real (pinnedPaths a b ⁻¹' chainRobust k δ L ε)

end OracleCount.PseudoRegular
