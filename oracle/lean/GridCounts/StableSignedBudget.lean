module
public import GridCounts.StableBudget
public import GridCounts.StableSignedBudgetBound
import Mathlib.Tactic

/-! # A uniform width budget for signed optimizers

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Apply the dyadic width estimate on one event for all small prices.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_signed_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃β : ℝ⦄, |β| ≤ h →
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
              markBudget t x j ≤ K*t ∧ turnNear (latticeSites 0 u) 0 (u*k)
                (δ*((k:ℝ)*u)*u) (linePath p) x j :=
  stable_signed_budget_of_budget hR hq (stable_budget R hR)

end OracleCount.GridCone
