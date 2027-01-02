module

public import RegularSecond.Counter.Regular

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

theorem env_tendsto : Tendsto (fun n : ℕ => env n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => 4 / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  simpa only [env, add_div, add_zero, Function.comp_def] using
    (h.add h').comp (tendsto_natCast_atTop_atTop (R := ℝ))

variable {N : ℕ → ℕ} (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1))
include h16 hN

theorem series_dist (k : ℕ) (x : ℝ) :
    |series N x - (1/4 + ∑ i ∈ Finset.range k, wk (N i) x)| ≤ 16 * env (N k) := by
  have he := (summable_nat_add_iff k).mpr (env_sum h16 hN)
  have hs := summable_wk h16 hN x
  have hw := (summable_nat_add_iff k).mpr hs
  rw [series, ← hs.sum_add_tsum_nat_add k, add_sub_add_left_eq_sub, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hw.norm).trans ((hw.norm.tsum_le_tsum ?_ (he.mul_left 8)).trans ?_)
  · intro i
    rw [Real.norm_eq_abs]
    exact wk_abs (by exact_mod_cast (show 1 ≤ N (i+k) by have := h16 (i+k); omega)) x
  · rw [tsum_mul_left]
    linarith [env_tail h16 hN k]

theorem series_continuous : Continuous (series N) := by
  unfold series
  apply continuous_const.add
  refine continuous_tsum (fun i => ?_) ((env_sum h16 hN).mul_left 8) (fun i x => ?_)
  · unfold wk Values.waveSlope
    fun_prop
  · rw [Real.norm_eq_abs]
    exact wk_abs (by exact_mod_cast (show 1 ≤ N i by have := h16 i; omega)) x

end OracleCount.RegularSecond.Counter
