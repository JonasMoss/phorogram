module

public import PseudoRegular.MenuWeighted
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset
variable {n m : ℕ}

private theorem grid_mean_dot (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ) :
    (∑ i, p i * ∑ a, gridMean p x a * x i a) = gridB p x := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm (p _) (gridMean p x a),← mul_sum]
  rw [sq]
  rfl

theorem grid_first_sum (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ) (t : ℝ) (q : Fin n → ℝ) :
    (∑ i, p i * ((∑ a, (x i a)^2) - q i + 2*t*∑ a, (x i a - gridMean p x a)*x i a)) =
      gridR p x - (∑ i, p i*q i) + 2*t*(gridR p x - gridB p x) := by
  simp_rw [sub_mul, ← sq, sum_sub_distrib, mul_add, mul_left_comm (p _) (2*t),
    sum_add_distrib, ← mul_sum]
  rw [← grid_mean_dot p x]
  unfold gridR
  simp_rw [mul_sub, sum_sub_distrib]
  ring

theorem grid_second_sum (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ)
    (y : Fin n → Fin n → Fin m → ℝ) (t : ℝ) (T : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ht : 0 ≤ t)
    (hy : ∀ i j, ∑ a, (y i j a)^2 ≤ ∑ a, (x j a)^2) :
    gridB p x - (∑ i, p i*∑ j, p j*T i j) - 8*t*gridR p x ≤
      ∑ i, ∑ j, (p i*p j) * ((∑ a, x i a*x j a) - T i j +
        2*t*∑ a, (x i a + x j a - 2*gridMean p x a)*y i j a) := by
  have hd : (∑ i, p i * ∑ j, p j * ∑ a, x i a * x j a) = gridB p x := by
    rw [← grid_mean_dot]
    refine sum_congr rfl fun i _ => congrArg (p i * ·) ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm (p _) (x i a),← mul_sum]
    rw [mul_comm]
    rfl
  have he := grid_cross_error p hp hs x y hy
  simp_rw [neg_mul, sum_neg_distrib,mul_neg,sum_neg_distrib,mul_neg,sum_neg_distrib] at he
  simp_rw [mul_assoc (p _) (p _),mul_add,mul_sub,mul_left_comm (p _) (2*t),
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [hd]
  linarith [mul_le_mul_of_nonneg_left he ht]

end OracleCount.PseudoRegular
