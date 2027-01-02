module
public import KernelSlope.UniformFifth
import Mathlib.Tactic

/-! # Scaled slope consistency at the fifth-root bandwidth

For oracle/notes/ratio-one-general.md, §1. After multiplying by
√λ, both the bias and the noise vanish if λ log n / n^(2/5) → 0.
In particular this allows every power λ = n^a with a < 2/5.
-/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem fifth_rate {l : ℕ → ℝ} (hl : ∀ᶠ n in atTop, 0 ≤ l n)
    (h : Tendsto (fun n : ℕ => l n * log (n:ℝ) / (n:ℝ)^((2:ℝ)/5)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √(l n) * (fifthBandwidth n +
      √(log (n:ℝ) / ((n:ℝ)*fifthBandwidth n^3)))) atTop (𝓝 0) := by
  have ht := h.sqrt.add h.sqrt
  rw [Real.sqrt_zero,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => by unfold fifthBandwidth; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hl,hn.eventually_gt_atTop 0,(tendsto_log_atTop.comp hn).eventually_ge_atTop 1]
    with n hln hp hlog
  change 1 ≤ log (n:ℝ) at hlog
  have he : (n:ℝ)*fifthBandwidth n^3 = (n:ℝ)^((2:ℝ)/5) := by
    rw [fifthBandwidth,← rpow_mul_natCast hp.le]
    nth_rw 1 [← rpow_one (n:ℝ)]
    rw [← rpow_add hp]
    norm_num
  have hb : fifthBandwidth n ≤ √(log (n:ℝ)/(n:ℝ)^((2:ℝ)/5)) := by
    apply Real.le_sqrt_of_sq_le
    rw [fifthBandwidth,← rpow_mul_natCast hp.le,le_div_iff₀ (by positivity),
      ← rpow_add hp]
    norm_num
    exact hlog
  rw [he,mul_div_assoc,Real.sqrt_mul hln]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hb _) (sqrt_nonneg _)).trans_eq (mul_add _ _ _)

theorem fifth_rate_power {a : ℝ} (ha : a < 2/5) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ (n:ℝ)^a) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^a * log (n:ℝ) / (n:ℝ)^((2:ℝ)/5)) atTop (𝓝 0) := by
  refine ⟨Eventually.of_forall fun n => by positivity,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ((isLittleO_log_rpow_atTop (sub_pos.mpr ha)).tendsto_div_nhds_zero.comp hn).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with n hp
  rw [Function.comp_apply,rpow_sub hp,div_div_eq_mul_div,mul_comm]

end OracleCount.KernelSlope
