module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Summation by parts for a perturbed histogram

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
The discrepancy d is zero at the two ends. The linear term in
the change of loss therefore only sees jumps of the residual slopes.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n : ℕ} {d s l : ℕ → ℝ} {L ε : ℝ}

/-- The endpoint terms disappear, including for zero or one bin. -/
theorem cost_abel (s : ℕ → ℝ) (h0 : d 0 = 0) (hn : d n = 0) :
    ∑ i ∈ Finset.range n, s i * (d (i+1) - d i) =
      ∑ i ∈ Finset.range (n-1), (s i - s (i+1)) * d (i+1) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,mul_sub,sub_mul,Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ,Finset.sum_range_succ' (fun i => s i * d i),h0,hn]
    simp

theorem cost_abel_bound (s : ℕ → ℝ) (h0 : d 0 = 0) (hn : d n = 0)
    (hd : ∀ i ≤ n, |d i| ≤ ε) :
    |∑ i ∈ Finset.range n, s i * (d (i+1) - d i)| ≤
      ε * ∑ i ∈ Finset.range (n-1), |s i - s (i+1)| := by
  rw [cost_abel s h0 hn,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have := Finset.mem_range.mp hi
  rw [abs_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hd _ (by omega)) (abs_nonneg _)

theorem cost_quadratic_bound (hL : 0 < L) (hl : ∀ i < n, 1/L ≤ l i)
    (hd : ∀ i ≤ n, |d i| ≤ ε) :
    (∑ i ∈ Finset.range n, |(d (i+1) - d i)^2 / l i|) ≤ 4*ε^2*L*n := by
  have h (i : ℕ) (hi : i < n) : |(d (i+1) - d i)^2 / l i| ≤ 4*ε^2*L := by
    have hp : 0 < l i := lt_of_lt_of_le (by positivity) (hl i hi)
    have hu : |d (i+1) - d i| ≤ 2*ε :=
      (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hd _ hi) (hd _ hi.le))
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp,mul_assoc]
    have hv : 1 ≤ L*l i := (div_le_iff₀' hL).mp (hl i hi)
    have hw := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow] at hw
    exact hw.trans (by norm_num; nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hv)])
  refine (Finset.sum_le_sum (s := Finset.range n) fun i hi => h i (Finset.mem_range.mp hi)).trans ?_
  simp [mul_comm]

theorem cost_perturbation (s : ℕ → ℝ) (h0 : d 0 = 0) (hn : d n = 0)
    (hL : 0 < L) (hl : ∀ i < n, 1/L ≤ l i) (hd : ∀ i ≤ n, |d i| ≤ ε) :
    |∑ i ∈ Finset.range n,
      (2 * (s i * (d (i+1) - d i)) + (d (i+1) - d i)^2 / l i)| ≤
      2*ε*(∑ i ∈ Finset.range (n-1), |s i - s (i+1)|) + 4*ε^2*L*n := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_abel_bound s h0 hn hd) (by norm_num)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (cost_quadratic_bound hL hl hd)

end OracleCount.GridCone
