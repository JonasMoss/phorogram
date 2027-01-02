module
public import GridCounts.CostError
import Mathlib.Tactic

/-! # Mesh powers in the cost comparison

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Under the count bound the negative price contributes at most a constant
to the cost and a factor L^(1/10) to the variation of the heights.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {L K β β₀ : ℝ} {n : ℕ}

private theorem step_price_le (hL : 0 < L) (hβ : |β| ≤ β₀) :
    max (-(β*L^(-(6:ℝ)/5))) 0 ≤ β₀*L^(-(6:ℝ)/5) := by
  have := (abs_nonneg _).trans hβ
  apply max_le _ (by positivity)
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hβ) (by positivity)

theorem step_price_cost (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hn : (n:ℝ) ≤ K*L^((1:ℝ)/5)) (hβ : |β| ≤ β₀) :
    n*max (-(β*L^(-(6:ℝ)/5))) 0 ≤ β₀*K := by
  have hl := zero_lt_one.trans_le hL
  have hk := zero_lt_one.trans_le hK
  have hb := (abs_nonneg _).trans hβ
  calc
    _ ≤ K*L^((1:ℝ)/5) * (β₀*L^(-(6:ℝ)/5)) :=
      mul_le_mul hn (step_price_le hl hβ) (le_max_right _ _) (by positivity)
    _ = β₀*K/L := by
      rw [mul_mul_mul_comm,← Real.rpow_add hl,show (1:ℝ)/5 + -6/5 = -1 by norm_num,
        Real.rpow_neg_one, mul_comm K β₀,div_eq_mul_inv]
    _ ≤ _ := div_le_self (by positivity) hL

theorem step_price_variation (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hn : (n:ℝ) ≤ K*L^((1:ℝ)/5)) (hβ : |β| ≤ β₀) :
    n*√(2*max (-(β*L^(-(6:ℝ)/5))) 0*L) ≤
      √(2*β₀)*K*(if β = 0 then 0 else L^((1:ℝ)/10)) := by
  split_ifs with h
  · simp [h]
  have hl := zero_lt_one.trans_le hL
  have hk := zero_lt_one.trans_le hK
  have hb := (abs_nonneg _).trans hβ
  calc
    _ ≤ K*L^((1:ℝ)/5) * √(2*(β₀*L^(-(6:ℝ)/5))*L) := by
      apply mul_le_mul hn _ (sqrt_nonneg _) (by positivity)
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (step_price_le hl hβ) (by norm_num)) hl.le)
    _ = _ := by
      rw [← mul_assoc (2:ℝ),mul_assoc (2*β₀),← Real.rpow_add_one hl.ne',
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L^_),← Real.rpow_mul hl.le,
        mul_mul_mul_comm,← Real.rpow_add hl, mul_comm K]
      norm_num

theorem step_count_mesh (hL : 1 ≤ L) (hn : (n:ℝ) ≤ K*L^((1:ℝ)/5)) :
    L*n ≤ K*L^((6:ℝ)/5) := by
  have hl := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_left hn hl.le).trans_eq ?_
  rw [mul_comm L, mul_assoc,← Real.rpow_add_one hl.ne']
  norm_num

end OracleCount.GridCone
