module

public import Budget.SmallOrder
public import Budget.OrderMain
public import Budget.OrderFinite
public import Budget.OrderWave
public import Budget.OrderPlace

/-! # The price of few bins has order l^{-5}

`budget_order` and `budget_slow` without hypothesis on the constant P. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

/-- **The price of few bins has order l^{-5}.** The best histogram with at most l n^{1/3} bins has
loss about G(l) n^{-2/3}, and the best histogram of all has the constant C ∫ (f|f'|)^{2/3}. The
constants c, K do not depend on f. Here Q = ∫ |f'|^{2/3} f^{-1/6} is finite. -/
theorem budget_order : ∃ c K : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ l : ℝ in atTop, c * (budgetQ f).toReal^6 / l^5 ≤
        budgetG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ∧
      ∀ l : ℝ, 0 < l → budgetG f l - SharpRisk.sharpC *
        ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ K * (budgetQ f).toReal^6 / l^5 :=
  budget_order_of priceP_order

/-- If Q is infinite the price of few bins falls more slowly than l^{-5}. Such densities exist
(`exists_budgetQ_top`). -/
theorem budget_slow (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l : ℝ => l^5 * (budgetG f l - SharpRisk.sharpC *
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) atTop atTop := budget_slow_of priceP_order h hQ

end OracleCount.Budget
