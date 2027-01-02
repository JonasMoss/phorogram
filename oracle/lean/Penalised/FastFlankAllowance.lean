module
public import Penalised.FastFlankScales
import Mathlib.Tactic

/-! One logarithmic allowance handles the count cap, the dyadic survival statistic and the number of cell means. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankAllowance
open Real Set Filter Topology PressureGrid PressureSlope RigidityTheorem FlankBudget SurvivalGrid SurvivalMenu FlankMesh FlankScales
open scoped Classical

variable {m D L J K N : ℕ} {p : ℝ} {G : Grid m}

def factor := 14000012 + 4 * √(10 * SurvivalDyadic.constant^4) * (500:ℝ)^((7:ℝ)/2)
def allowance (p : ℝ) := factor * (log p)^((7:ℝ)/2)

theorem cap (hl : 1 ≤ log p) : FlankTotal.cost p ≤ allowance p := by
  have hf : 14000012 ≤ factor := le_add_of_nonneg_right (by positivity)
  have hh : log p ≤ (log p)^((7:ℝ)/2) := by
    simpa using rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ) ≤ 7/2)
  exact (show FlankTotal.cost p ≤ 14000012 * log p by unfold FlankTotal.cost; linarith).trans
    (mul_le_mul hf hh (by linarith) (by linarith))

theorem cost (hl : 1 ≤ log p) :
    4 * SurvivalPilot.cost (SurvivalScale.budget p) ≤ allowance p := by
  have h₀ : 0 ≤ log p := by linarith
  rw [SurvivalScale.budget,SurvivalSaving.cost_power (by positivity),mul_rpow (by norm_num) h₀]
  unfold allowance factor
  linarith only [show 0 ≤ log p ^ ((7:ℝ)/2) by positivity]

theorem means (hp : 1 ≤ p) (hl : 1 ≤ log p) (hc : Choice G p L N K J) :
    (N:ℝ) ≤ len p ^ 2 * (allowance p * p^(-exponent)) := by
  have hp' : 0 < p := by linarith
  have hk : 0 < len p :=
    (show 0 < p^((1:ℝ)/3) by positivity).trans_le (Nat.le_ceil _)
  have hu : 2 ≤ allowance p := by have := cap hl; unfold FlankTotal.cost at this; linarith
  have he : p^((1:ℝ)/6) ≤ len p * p^(-exponent) := by
    rw [rpow_neg hp'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),← rpow_add hp']
    exact (rpow_le_rpow_of_exponent_le hp (show (1:ℝ)/6+exponent ≤ 1/3 by
      unfold exponent; norm_num)).trans (Nat.le_ceil _)
  refine le_trans (b := len p * 2 * p^((1:ℝ)/6)) ?_ ?_
  · have h := mul_le_mul_of_nonneg_left hc.lower (Nat.cast_nonneg (α := ℝ) N)
    rw [← hc.length]
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left he hk.le,mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ len p^2 * p^(-exponent))]

theorem size (h : Family G p D L) (hc : Choice G p L N K J)
    (hp : 125 ≤ p) (hk : 1025 ≤ len p) (hl : 1 ≤ log p) :
    FlankBudget.Size p (SurvivalScale.threshold p) (allowance p) 4 (SurvivalScale.budget p) N K J := by
  have hL : 0 < L := by linarith [h.blocks]
  have hn := hc.positive
  have hm : 2^(K-J)*2^J ≤ m := by
    rw [← pow_add,Nat.sub_add_cancel hc.depth,hc.grid]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨hc.depth,SurvivalScale.counts (by linarith) (by positivity) hm (experiment h hk).dimension,
    FlankScales.cells hk hc,means (by linarith) hl hc,cost hl,cap hl⟩

end OracleCount.Penalised.Extreme.Fast.FlankAllowance
