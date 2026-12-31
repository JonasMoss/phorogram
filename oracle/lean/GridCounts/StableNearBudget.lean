module
public import GridCounts.StableBudget
public import GridCounts.StableNearBudgetBound
import Mathlib.Tactic

/-! # A uniform width budget for all near minimizers

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Apply the dyadic width estimate after controlling the number
of bins at excess at most the window length times the mesh.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_near_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k)
            ((k:ℝ)*u*u) (linePath p) x j → markBudget t x j ≤ K*t :=
  stable_near_budget_of_budget hR hq (stable_budget R hR)

end OracleCount.GridCone
