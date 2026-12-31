import Greedy.BlockFitted
import Penalised.Homogeneous

/-!
# Local lines: an example and the axioms

The density is 3x². It is not a line, and it is zero at 0. The best constant is C*·18^(2/3)/3.

The axioms must be `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Set Filter GreedyStuck OracleCount
open OracleCount.GeneralPilot (sampleLaw oracleLoss)
open scoped Topology
noncomputable section
namespace GreedyBlock

theorem square_h1 : H1Density (fun x => 3*x^2) := OracleCount.Penalised.square_h1

theorem square_energy : ∫ x in (0:ℝ)..1, (3*x^2*|deriv (fun x : ℝ => 3*x^2) x|)^(2/3:ℝ) = 18^(2/3:ℝ)/3 := by
  have h : ∀ x ∈ uIcc (0:ℝ) 1, (3*x^2*|deriv (fun x : ℝ => 3*x^2) x|)^(2/3:ℝ) = 18^(2/3:ℝ)*x^2 := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hd : deriv (fun x : ℝ => 3*x^2) x = 6*x := by
      have := ((hasDerivAt_pow 2 x).const_mul 3).deriv
      rw [this]; norm_num; ring
    rw [hd, abs_of_nonneg (by linarith [hx.1]), show 3*x^2*(6*x) = 18*x^3 by ring,
      Real.mul_rpow (by norm_num) (pow_nonneg hx.1 3), ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.1]
    norm_num
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

theorem local_lines_example : ∃ J s K : ℕ → ℕ, Tendsto K atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/(s n*J n)) atTop atTop ∧
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (U n) (sampleLaw (fun x => 3*x^2) n)) ∧
      (∀ᶠ n in atTop, FitBounded (fun x => 3*x^2) n (J n) (s n) (GreedyOdds.first (K n)) (U n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw (fun x => 3*x^2) n) atTop
        (𝓝 (OracleCount.SharpRisk.sharpC * (18^(2/3:ℝ)/3))) := by
  obtain ⟨J, s, K, h1, h2, -, U, h3, h4, h5, -⟩ := local_lines_best square_h1
  rw [square_energy] at h5
  exact ⟨J, s, K, h1, h2, U, h3, h4, h5⟩

#print axioms local_lines_uniform
#print axioms fitted_uniform
#print axioms local_lines_best
#print axioms local_lines_example

end GreedyBlock
