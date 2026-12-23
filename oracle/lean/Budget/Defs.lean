module

public import Threshold.Final
public import SharpRisk.Main

/-! # The loss with at most l n^{1/3} bins: definitions

A price s per bin is added to the model behind `sharpC`. `priceP s` is the least mean cost per unit
length, and `priceP 0` is `sharpC`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

/-- Mean of the least cost of a chain over m cells of length d, with a price s per bin. -/
def priceRisk (s a b d : ℝ) (m : ℕ) : ℝ :=
  ∫ g, SharpRisk.opt (fun i j => SharpRisk.modelCost a b d g i j + s) m ∂gaussLaw

/-- P(s): the least mean cost per unit length with a price s per bin. -/
def priceP (s : ℝ) : ℝ :=
  ⨅ p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2}, priceRisk s 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)

/-- G*(t) = ∫ (f|f'|)^(2/3) P(t/f). Where f = 0 the first factor is 0. -/
def priceG (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) * priceP (t / f x)

/-- G(l) = sup over prices t ≥ 0 of G*(t) - l t. -/
def budgetG (f : ℝ → ℝ) (l : ℝ) : ℝ := ⨆ t : {t : ℝ // 0 ≤ t}, (priceG f t - l * t)

/-- The least loss of a histogram of the sample with at most K bins. -/
def budgetLoss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B ∧ B.card ≤ K}, histLoss f X B

/-- The least value of n times the loss plus a price t per bin. -/
def pricedLoss {n : ℕ} (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, (n * histLoss f X B + t * B.1.card)

/-- Q = ∫ |f'|^(2/3) f^(-1/6), in [0,∞]. Points with f = 0 or f' = 0 do not count. -/
def budgetQ (f : ℝ → ℝ) : ENNReal :=
  ∫⁻ x in Icc (0:ℝ) 1, if 0 < f x then
    ENNReal.ofReal (|deriv f x|^(2/3:ℝ) * (f x)^(-(1/6):ℝ)) else 0

end OracleCount.Budget
