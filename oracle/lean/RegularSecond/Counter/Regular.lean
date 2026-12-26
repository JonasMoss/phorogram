module

public import RegularSecond.Counter.Defs

/-! # Uniform convergence of a sparse wave series and geometric tail control -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

/-- A decreasing majorant for the wave amplitude. -/
def env (x : ℝ) := (log x + 4) / √x

theorem env_pos {x : ℝ} (h : 1 ≤ x) : 0 < env x :=
  div_pos (by linarith [log_nonneg h]) (sqrt_pos.mpr (by linarith))

theorem env_cmp {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    env y * √(√(y/x)) ≤ env x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 1 ≤ √(√(y/x)) := one_le_sqrt.mpr (one_le_sqrt.mpr ((one_le_div hx0).mpr hy))
  have h2 := log_le_sub_one_of_pos (show 0 < √(√(y/x)) by positivity)
  rw [log_sqrt (by positivity), log_sqrt (by positivity), log_div hy0.ne' hx0.ne'] at h2
  have h3 : log y + 4 ≤ (log x + 4) * √(√(y/x)) := by
    nlinarith [log_nonneg hx]
  unfold env
  calc
    _ ≤ ((log x + 4) * √(√(y/x))) / √y * √(√(y/x)) := by gcongr
    _ = _ := by
      rw [div_mul_eq_mul_div, mul_assoc, mul_self_sqrt (by positivity), sqrt_div hy0.le]
      field_simp

theorem env_anti {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) : env y ≤ env x :=
  (le_mul_of_one_le_right (env_pos (hx.trans hy)).le
    (one_le_sqrt.mpr (one_le_sqrt.mpr ((one_le_div (by linarith : 0 < x)).mpr hy)))).trans
      (env_cmp hx hy)

theorem env_drop {x y : ℝ} (hx : 1 ≤ x) (hy : 16 * x ≤ y) : env y ≤ 1/2 * env x := by
  have hxy : x ≤ y := by linarith
  have hr : 2 ≤ √(√(y/x)) := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by linarith : 0 < x)]
    linarith
  have h := mul_le_mul_of_nonneg_left hr (env_pos (hx.trans hxy)).le
  linarith [env_cmp hx hxy]

theorem coeff_eq {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    amp n * (π * ↑(2*n)) = 2 * π * (log n / √n) := by
  have : 0 < (n:ℝ) := by linarith
  rw [amp, show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add this, rpow_one, ← sqrt_eq_rpow]
  push_cast
  field_simp

theorem wk_abs {n : ℕ} (hn : 1 ≤ (n:ℝ)) (x : ℝ) : |wk n x| ≤ 8 * env n := by
  have h := log_nonneg hn
  rw [wk, Values.waveSlope, coeff_eq hn, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := mul_le_of_le_one_right (show 0 ≤ 2 * π * (log n / √n) by positivity)
    (abs_cos_le_one (π * ↑(2*n) * x))
  refine h1.trans ?_
  unfold env
  gcongr <;> linarith [pi_lt_four]

variable {N : ℕ → ℕ} (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1))
include h16 hN

theorem env_sum : Summable (fun i => env (N i)) := by
  refine summable_of_ratio_norm_eventually_le (show (1/2:ℝ) < 1 by norm_num) (.of_forall ?_)
  intro i
  have hn (j : ℕ) : 1 ≤ (N j : ℝ) := by exact_mod_cast (show 1 ≤ N j by have := h16 j; omega)
  rw [norm_of_nonneg (env_pos (hn (i + 1))).le, norm_of_nonneg (env_pos (hn i)).le]
  exact env_drop (hn i) (by exact_mod_cast hN i)

theorem summable_wk (x : ℝ) : Summable fun i => wk (N i) x := by
  refine Summable.of_norm_bounded ((env_sum h16 hN).mul_left 8) fun i => ?_
  rw [Real.norm_eq_abs]
  exact wk_abs (by exact_mod_cast (show 1 ≤ N i by have := h16 i; omega)) x

theorem env_tail (k : ℕ) : ∑' i, env (N (i+k)) ≤ 2 * env (N k) := by
  have hs := (summable_nat_add_iff k).mpr (env_sum h16 hN)
  have h : (∑' i, env (N (i+k+1))) ≤ ∑' i, 1/2 * env (N (i+k)) := by
    refine Summable.tsum_le_tsum (fun i => env_drop ?_ ?_) ?_ (hs.mul_left _)
    · have := h16 (i+k)
      exact_mod_cast (show 1 ≤ N (i+k) by omega)
    · exact_mod_cast hN (i+k)
    · simpa [Nat.add_assoc, Nat.add_comm 1] using (summable_nat_add_iff 1).mpr hs
  rw [tsum_mul_left] at h
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.add_right_comm _ 1 k] at he
  linarith

end OracleCount.RegularSecond.Counter
