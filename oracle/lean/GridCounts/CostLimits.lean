module
public import GridCounts.CostLimitsBase
public import GridCounts.CostSlopeBase
public import KernelSlope.OscGridScale
import Mathlib.Tactic

/-! # Scaled comparison errors on the two polynomial grid ranges

For oracle/notes/ratio-one-general.md, §§1 and 5, (5.1).
The deterministic oscillation allowance includes the cutoff error.
A logarithmic tolerance absorbs both terms uniformly for large samples.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A a : ℝ} {G : ℕ → ℝ}

private theorem step_log_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ)/cubeTime n :=
  .of_forall fun n => div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity)

theorem stepOmega_log (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, stepOmega A n ≤ (A+1)*(log (n:ℝ)/cubeTime n) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hc.eventually_ge_atTop 1,(tendsto_log_atTop.comp hc).eventually_ge_atTop 1]
    with n hn hlog
  change 1 ≤ log (n:ℝ) at hlog
  have hs : √(log (n:ℝ)) ≤ log (n:ℝ) := by
    nlinarith [sq_sqrt (zero_le_one.trans hlog)]
  have hm : cubeTime n ≤ (n:ℝ)^10 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  unfold stepOmega
  rw [add_mul,one_mul,mul_div_assoc]
  have ht : 0 < cubeTime n := by
    have := zero_lt_one.trans_le hn
    unfold cubeTime
    positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs ht.le) hA)
    (div_le_div₀ (zero_le_one.trans hlog) hlog ht hm)

private theorem step_grid_scale {q : ℝ} (hA : 0 ≤ A)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hL : ∀ᶠ n in atTop, 1 ≤ G n/cubeTime n)
    (hq : 0 < q) (ha : (a-1/3)*q < 1/3) (ha' : a-1/3 < 2/5) :
    Tendsto (fun n => (G n/cubeTime n)^q * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (G n/cubeTime n)^q * stepOmega A n) atTop (𝓝 0) := by
  have hG' : ∀ᶠ n : ℕ in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a := by
    filter_upwards [hG,hL,eventually_gt_atTop (0:ℕ)] with n hg hl hn
    have ht : 0 < cubeTime n := by unfold cubeTime; positivity
    exact ⟨(by positivity : 0 ≤ 1 * cubeTime n).trans ((le_div_iff₀ ht).mp hl),hg⟩
  have hlog : Tendsto (fun n => (G n/cubeTime n)^q * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0) := by
    simpa only [cubeTime,mul_div_assoc] using (KernelSlope.osc_grid_scale hG' hq ha ha').2.1
  refine ⟨hlog,?_⟩
  have hh := hlog.const_mul (A+1)
  rw [mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [hL] with n hl
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) q) (stepOmega_nonneg hA n)
  filter_upwards [hL,stepOmega_log hA] with n hl ho
  rw [mul_left_comm (A+1)]
  exact mul_le_mul_of_nonneg_left ho (Real.rpow_nonneg (zero_le_one.trans hl) q)

theorem stepRate_one_grid (hA : 0 ≤ A) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hL : ∀ᶠ n in atTop, 1 ≤ G n/cubeTime n) :
    Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) *
      stepRate (G n/cubeTime n) 0 (log (n:ℝ)/cubeTime n) (stepOmega A n)) atTop (𝓝 0) := by
  obtain ⟨hlog,hω⟩ := step_grid_scale (q := 17/5) hA hG hL (by norm_num)
    (by linarith) (by linarith)
  exact stepRate_one_limit hL step_log_nonneg hlog hω

theorem stepRate_two_grid (hA : 0 ≤ A) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hL : ∀ᶠ n in atTop, 1 ≤ G n/cubeTime n) (β : ℕ → ℝ) :
    Tendsto (fun n => G n/cubeTime n *
      stepRate (G n/cubeTime n) (β n) (log (n:ℝ)/cubeTime n) (stepOmega A n)) atTop (𝓝 0) := by
  have hlog := (step_grid_scale (q := 11/10) hA hG hL (by norm_num)
    (by linarith) (by linarith)).1
  have hω := (step_grid_scale (q := 1) hA hG hL (by norm_num) (by linarith) (by linarith)).2
  simp only [Real.rpow_one] at hω
  exact stepRate_two_limit hL step_log_nonneg hlog hω β

end OracleCount.GridCone
