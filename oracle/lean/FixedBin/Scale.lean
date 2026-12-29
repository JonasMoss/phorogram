module

public import FixedBin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Scaling the two local scores in oracle/note/fixed-bin/README.md, “Proof order and local tools”.
Here m is the order of the population loss, and the empirical score is multiplied by √n. -/
open Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def scale (n m : ℕ) := (n : ℝ) ^ (-(1 / (2*(m:ℝ)-1)))

theorem scale_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < scale n m := by
  unfold scale
  positivity

theorem balance {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    √(n:ℝ) * scale n m ^ m = √(scale n m) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < 2*(m:ℝ)-1 := by linarith
  unfold scale
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul_natCast hn'.le, ← rpow_add hn',
    ← rpow_mul hn'.le]
  congr 1
  field_simp
  ring

theorem scale_zero {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n => scale n m) atTop (𝓝 0) := by
  have : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact (tendsto_rpow_neg_atTop (one_div_pos.mpr (by linarith : 0 < 2*(m:ℝ)-1))).comp
    tendsto_natCast_atTop_atTop

/-- A logarithmic count error divided by √n is negligible even on the spatial scale. -/
theorem small_log {m : ℕ} (hm : 2 ≤ m) (A B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, A * log n + B ≤ a * scale n m * √(n:ℝ) := by
  let p : ℝ := -(1 / (2*(m:ℝ)-1)) + 1/2
  have hp : 0 < p := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h : 0 < 2*(m:ℝ)-1 := by linarith
    unfold p
    field_simp
    linarith
  have hL := ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.const_mul A).add
    (tendsto_const_nhds (x := B) |>.div_atTop (tendsto_rpow_atTop hp))
  have h : ∀ᶠ x : ℝ in atTop, A * (log x / x ^ p) + B / x ^ p < a :=
    hL.eventually (gt_mem_nhds (by simpa))
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with n hn hh
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by positivity)] at hh
  unfold p at hh
  rw [rpow_add hn', ← sqrt_eq_rpow, ← mul_assoc] at hh
  exact hh.le

theorem separation : Tendsto (fun n : ℕ => scale n 4 / scale n 2) atTop atTop := by
  apply (show Tendsto (fun n : ℕ => (n:ℝ) ^ ((4:ℝ)/21)) atTop atTop from
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [scale, ← rpow_sub (by positivity : (0:ℝ) < n)]
  norm_num

end OracleCount.FixedBin
