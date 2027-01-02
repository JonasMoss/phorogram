module
public import GridCounts.TieRegime
public import GridCounts.CostGrid
import Mathlib.Tactic

/-! # Mesh assumptions for the law of large numbers

For oracle/notes/ratio-one-general.md §§1 and 5, Step 4. The comparison
uses the same linear target twice. Only the logarithmic error of the
strong approximation remains, even at signed prices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

structure LLNGrid (G : ℕ → ℝ) : Prop where
  fine : Tendsto (fun n => G n/cubeTime n) atTop atTop
  rate : Tendsto (fun n : ℕ => (G n/cubeTime n)^((11:ℝ)/10) * (log (n:ℝ)/cubeTime n))
    atTop (𝓝 0)

namespace LLNGrid

variable {G : ℕ → ℝ} (h : LLNGrid G)
include h

theorem regime : SampleRegime cubeTime G :=
  log_grid_regime (by norm_num : (1:ℝ) ≤ 11/10) h.fine h.rate

theorem omega_limit {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun n => G n/cubeTime n * stepOmega A n) atTop (𝓝 0) := by
  have ht := h.rate.const_mul (A+1)
  rw [mul_zero] at ht
  have hl := h.fine.eventually_ge_atTop 1
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hl] with n hn
    exact mul_nonneg (zero_le_one.trans hn) (stepOmega_nonneg hA n)
  filter_upwards [hl,stepOmega_log hA] with n hn ho
  rw [mul_left_comm (A+1)]
  exact mul_le_mul (Real.self_le_rpow_of_one_le hn (by norm_num)) ho
    (stepOmega_nonneg hA n) (by have := zero_le_one.trans hn; positivity)

theorem small_price (H : ℝ) :
    ∀ᶠ n in atTop, H*(G n/cubeTime n)*
      stepRate (G n/cubeTime n) 1 (log (n:ℝ)/cubeTime n) (stepOmega 0 n) ≤ 1/2 := by
  have hl := h.fine.eventually_ge_atTop 1
  have hu : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ)/cubeTime n :=
    .of_forall fun n => div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity)
  have hw := h.omega_limit (A := 0) le_rfl
  have ht := (stepRate_two_limit hl hu h.rate hw (fun _ => 1)).const_mul H
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [mul_assoc]
  exact le_of_lt hn

end LLNGrid

theorem lln_grid_of_tie {G : ℕ → ℝ}
    (hg : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) : LLNGrid G := by
  refine ⟨hg,squeeze_zero' ?_ ?_ hu⟩
  · filter_upwards [hg.eventually_gt_atTop 0] with n hn
    exact mul_nonneg (by positivity)
      (div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity))
  filter_upwards [hg.eventually_ge_atTop 1] with n hn
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn (by norm_num))
    (div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity))

end OracleCount.GridCone
