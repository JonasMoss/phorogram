import Survey.EqualWords
import Survey.Tame
import PoleRisk

/-! # Equal bins at a pole

At a pole equal bins do much worse than the best bins. For (1-β) x^(-β) the exponent of their mean loss is
(1-2β)/(2(1-β)), also for the best number of bins. It is less than 1/2, and near 0 if β is near 1/2. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey

theorem fixedNumber_eq (f : ℝ → ℝ) (n : ℕ) :
    fixedNumber f (squareLoss f) n = OracleCount.FixedPlaces.equalRisk f n := by
  simp only [fixedNumber, squareLoss, loss_hist, samples_eq]; rfl

/-- **Equal bins at a pole.** Let f(x) = (1-β) x^(-β) on (0,1], with 0 < β < 1/2. Take the least mean loss of m equal
bins over all m ≥ 1, chosen with f known. It is of order n^(-(1-2β)/(2(1-β))). -/
theorem equal_poles {β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) : ∃ c A : ℝ, 0 < c ∧ c < A ∧ ∀ᶠ n : ℕ in atTop,
    c * (n:ℝ)^(-((1-2*β)/(2*(1-β)))) ≤ fixedNumber (pole β) (squareLoss (pole β)) n ∧
    fixedNumber (pole β) (squareLoss (pole β)) n ≤ A * (n:ℝ)^(-((1-2*β)/(2*(1-β)))) := by
  simp only [fixedNumber_eq]
  exact OracleCount.PoleRisk.pow_equal h0 h1

end Survey
