# The loss with at most $\lambda n^{1/3}$ bins: contract for Lean

The proof on paper is [bin-budget.md](../bin-budget.md). The definitions are in `oracle/lean/Budget/Defs.lean`. The statements below were elaborated with `sorry` as proof. They are targets. Proved so far: `priceP_zero` (`Budget/PriceConst.lean`), `priced_tendsto` (`Budget/PriceLimit.lean`), `budget_tendsto` (`Budget/LimitBudget.lean`) and `budget_small` (`Budget/LimitFun.lean`). `budget_order` and `budget_slow` are proved with `priceP_order` as a hypothesis (`Budget/OrderMain.lean`). `Sure` means: outside events of probability at most $C/n^2$.

```lean
import Budget.Defs
open MeasureTheory Set Filter OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot
open OracleCount.Budget OracleCount.AlmostSure
open scoped Topology
variable {f : ℝ → ℝ}

/-- With price 0 the constant is the one of the oracle. -/
theorem priceP_zero : priceP 0 = SharpRisk.sharpC := sorry

/-- (1) The priced limit, in the mean and outside events of probability C/n². -/
theorem priced_tendsto (h : H1Density f) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, pricedLoss f t X ∂GeneralPilot.sampleLaw f n) / (n:ℝ)^(1/3:ℝ))
      atTop (𝓝 (priceG f t)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |pricedLoss f t X - priceG f t * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ) := sorry

/-- (2) The limit with at most l n^{1/3} bins. -/
theorem budget_tendsto (h : H1Density f) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂GeneralPilot.sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |(n:ℝ)^(2/3:ℝ) * budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ - budgetG f l| ≤ ε := sorry

/-- (3) Small prices. -/
theorem priceP_order : ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
      c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC) ∧
    ∀ s : ℝ, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ) := sorry

/-- (4) The price of few bins has order l^{-5}, with constants that do not depend on f. -/
theorem budget_order : ∃ c K : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ l : ℝ in atTop, c * (budgetQ f).toReal^6 / l^5 ≤
        budgetG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ∧
      ∀ l : ℝ, 0 < l → budgetG f l - SharpRisk.sharpC *
        ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ K * (budgetQ f).toReal^6 / l^5 := sorry

/-- (4) If Q is infinite the price of few bins falls more slowly than l^{-5}. -/
theorem budget_slow (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l : ℝ => l^5 * (budgetG f l - SharpRisk.sharpC *
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) atTop atTop := sorry

/-- (5) Very few bins: the bias of the best step function. -/
theorem budget_small (h : H1Density f) : ∃ K : ℝ, ∀ l : ℝ, 0 < l →
    (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / (12*l^2) ≤ budgetG f l ∧
    budgetG f l ≤ (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / (12*l^2) + K := sorry
```
