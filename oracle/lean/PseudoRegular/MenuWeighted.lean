module

public import PseudoRegular.MenuLinear
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset
variable {n m : ℕ}

/-- The squared norm of the mean projection is at most the mean energy. -/
theorem gridB_le_gridR (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x : Fin n → Fin m → ℝ) : gridB p x ≤ gridR p x := by
  unfold gridB gridR
  simp_rw [mul_sum]
  rw [sum_comm (f := fun i a => p i * (x i a)^2)]
  refine sum_le_sum fun a _ => ?_
  let u := gridMean p x a
  have ht : ∑ i, p i * (2*u*x i a - u^2) ≤ ∑ i, p i * (x i a)^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u-x i a)]) (hp i)
  simp_rw [mul_sub,mul_left_comm (p _) (2*u),sum_sub_distrib,← mul_sum,← sum_mul,hs] at ht
  change 2*u*u - 1*u^2 ≤ _ at ht
  change u^2 ≤ _
  linarith

/-- Coordinate form of the second integration by parts error bound. -/
theorem grid_cross_error (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x : Fin n → Fin m → ℝ) (y : Fin n → Fin n → Fin m → ℝ)
    (hy : ∀ i j, ∑ a, (y i j a)^2 ≤ ∑ a, (x j a)^2) :
    (∑ i, p i * ∑ j, p j * ∑ a, (-(x i a + x j a - 2*gridMean p x a) * y i j a)) ≤
      4*gridR p x := by
  let X (i : Fin n) := ∑ a, (x i a)^2
  have h (i j : Fin n) : (∑ a, (-(x i a + x j a - 2*gridMean p x a) * y i j a)) ≤
      X i/2 + gridB p x + 5/2*X j := by
    have he : (∑ a, (-(x i a + x j a - 2*gridMean p x a) * y i j a)) ≤
        ∑ a, ((x i a)^2/2 + (gridMean p x a)^2 + (x j a)^2/2 + 2*(y i j a)^2) := by
      refine sum_le_sum fun a _ => ?_
      nlinarith [sq_nonneg (x i a + y i j a),sq_nonneg (x j a + y i j a),
        sq_nonneg (gridMean p x a - y i j a)]
    simp_rw [sum_add_distrib,← sum_div,← mul_sum] at he
    unfold X gridB
    linarith [hy i j]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hp j)) (hp i))).trans ?_
  simp_rw [mul_add,mul_left_comm (p _) (5/2),sum_add_distrib,← sum_mul,hs,one_mul,← mul_sum]
  simp_rw [mul_add,sum_add_distrib,← sum_mul,hs,← mul_div_assoc,← sum_div]
  change gridR p x / 2 + 1 * gridB p x + 1 * (5 / 2 * gridR p x) ≤ _
  linarith [gridB_le_gridR p hp hs x]

end OracleCount.PseudoRegular
