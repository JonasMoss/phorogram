module
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # A negligible Gaussian tail at fixed separation

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The exponential
eventually beats n⁻¹³, while the prefactor is at most 1000 n².
-/

open Filter Real Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_tail_limit {b : ℕ → ℝ} {ζ : ℝ} (hz : 0 < ζ)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * Real.log (n:ℝ)) atTop (𝓝 0))
    (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop) :
    ∀ᶠ n in atTop, 1000 / (b n)^2 * Real.exp (-(ζ/8)^2/(8*(b n)^2)) ≤ 1/(n:ℝ)^10 := by
  have hpos : ∀ᶠ n in atTop, 0 < b n := hb.eventually self_mem_nhdsWithin
  have hsmall : Tendsto (fun n => 13 * b n * (b n * Real.log (n:ℝ))) atTop (𝓝 0) := by
    simpa using (((hb.mono_right nhdsWithin_le_nhds).const_mul 13).mul hlog)
  filter_upwards [hpos,htb.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1000,
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < (ζ/8)^2/8))] with n hb' ht hn hs
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hT : cubeTime n ≤ (n:ℝ) := rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hnb : 1 ≤ (n:ℝ) * b n :=
    ht.trans (mul_le_mul_of_nonneg_right hT hb'.le)
  have hpre : 1000 / (b n)^2 ≤ 1000 * (n:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
    nlinarith
  have hexp : (n:ℝ)^13 ≤ Real.exp ((ζ/8)^2/(8*(b n)^2)) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,
      le_div_iff₀ (by positivity)]
    norm_num
    linarith
  rw [neg_div,Real.exp_neg,← one_div]
  calc
    _ ≤ 1000 * (n:ℝ)^2 * (1/(n:ℝ)^13) := by gcongr
    _ = (1000 / (n:ℝ)) * (1/(n:ℝ)^10) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hn0).mpr hn')

end OracleCount.GridCone
