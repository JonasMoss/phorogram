import ClassRisk.Lower
import ClassRisk.Many

/-! # The lower bound of Theorem 8

`class_lower`: on the class with 0 < α ≤ 1 and b = 1/p - α in [0,1/2) no estimator has a better exponent than the
smaller one of 2α/(2α+1) and (1-2b)/(1-b). This is the lower bound in Theorem 8 of `oracle/entries/roughness.md`. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open LocalMinimax

theorem class_lower {α p L : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p) (hL : 0 < L) (hb : 0 ≤ 1/p - α)
    (hb1 : 1/p - α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ f, InClass α p L f ∧
        ENNReal.ofReal (c * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*(1/p-α))/(1-(1/p-α))))) ≤ risk est f := by
  rcases min_choice (2*α/(2*α+1)) ((1-2*(1/p-α))/(1-(1/p-α))) with h | h <;> rw [h]
  · exact many_lower hα hα1 hp hL
  · exact block_lower hα.le hp hL hb hb1

end OracleCount.ClassRisk
