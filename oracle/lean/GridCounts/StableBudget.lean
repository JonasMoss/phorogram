module
public import GridCounts.StableBudgetSum
public import GridCounts.StableWidth
import Mathlib.Tactic

/-! # An integrable bound on logarithmic widths

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Apply the single-scale estimate uniformly in the width.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real MeasureTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical

theorem stable_budget (R : ℝ) (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
        (∫ p, V p ∂lineLaw) ≤ C * (1/u)^((1:ℝ)/5) ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          markBudget ((1/u)^((1:ℝ)/5)) x j ≤ 2*j+V p :=
  stable_budget_of_width (stable_width R hR)

end OracleCount.GridCone
