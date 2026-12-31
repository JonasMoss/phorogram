import Greedy.RuleTheorem
import Greedy.BlockCheck

/-!
# One greedy rule: an example and the axioms

The density is 3x². It is not a line, and it is zero at 0. The best constant is C*·18^(2/3)/3. The rule is the same for
every other density in H¹[0,1].

The axioms must be `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Set Filter GreedyStuck OracleCount
open OracleCount.GeneralPilot
open scoped Topology
noncomputable section
namespace GreedyRule

theorem greedy_rule_example : ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (M : ∀ n : ℕ, (Fin n → ℝ) → ℕ)
    (H : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ), (∀ n, 0 < n → ∀ X, IsGreedyFit (cvSpline n (s n) X) X (M n X) (H n X)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x in (0:ℝ)..1, (H n X x - 3*x^2)^2) ∂sampleLaw (fun x => 3*x^2) n) atTop
        (𝓝 (OracleCount.SharpRisk.sharpC * (18^(2/3:ℝ)/3))) := by
  obtain ⟨s, M, H, -, -, -, h1, h2⟩ := greedy_rule
  have h3 := (h2 _ GreedyBlock.square_h1).risk
  rw [GreedyBlock.square_energy] at h3
  exact ⟨s, M, H, h1, h3⟩

#print axioms exists_step
#print axioms exists_fit
#print axioms fit_bound
#print axioms reaches
#print axioms greedy_rule
#print axioms greedy_rule_example

end GreedyRule
