module

public import Budget.LimitBudget
import Mathlib.Tactic

/-! # G* and G compared with the constant of the oracle

G*(0) is the constant of the oracle (`priceG_free`). The gain G*(t) - G*(0) is an integral of
P(t/f) - P(0) (`priceG_gain`), and bounds for this gain are bounds for G (`budgetG_gain_ge`,
`budgetG_gain_le`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {t l : ℝ}

theorem priceG_free (f : ℝ → ℝ) : priceG f 0 =
    SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  simp only [priceG, zero_div, priceP_zero]
  rw [intervalIntegral.integral_mul_const, mul_comm]

/-- The cost at x is integrable on [0,1]. -/
theorem price_integrable (h : H1Density f) (ht : 0 ≤ t) : IntervalIntegrable
    (fun x => (f x * |deriv f x|)^(2/3:ℝ) * priceP (t / f x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.congr_fun (priceD_integrable h.dens ht) (fun x hx => ?_) measurableSet_Ioc
  simp only [priceD, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

/-- The gain of the price t is an integral over x. -/
theorem priceG_gain (h : H1Density f) (ht : 0 ≤ t) : priceG f t - priceG f 0 =
    ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) * (priceP (t / f x) - SharpRisk.sharpC) := by
  rw [priceG, priceG, ← intervalIntegral.integral_sub (price_integrable h ht)
    (price_integrable h le_rfl)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [zero_div, priceP_zero, mul_sub]

theorem budgetG_gain_ge (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    priceG f t - priceG f 0 - l*t ≤ budgetG f l -
      SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [← priceG_free]
  linarith [budgetG_ge h hl ht]

theorem budgetG_gain_le {M : ℝ} (hM : ∀ t, 0 ≤ t → priceG f t - priceG f 0 - l*t ≤ M) :
    budgetG f l - SharpRisk.sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤ M := by
  rw [← priceG_free, sub_le_iff_le_add]
  exact ciSup_le fun t => by linarith [hM t.1 t.2]

end OracleCount.Budget
