module
public import KernelSlope.UniformFifthRate
import Mathlib.Tactic

/-! # Polynomial grids in the oscillation and slope conditions

For oracle/notes/ratio-one-general.md, §1, Theorems 1 and 2.
The mesh ratio λ = G/T is at most n^(a−1/3). The strict margins
in the two exponents absorb the logarithmic factors.
-/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem osc_grid_scale {G : ℕ → ℝ} {a q : ℝ}
    (hG : ∀ᶠ n : ℕ in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a)
    (hq : 0 < q) (ha : (a-1/3)*q < 1/3) (ha' : a-1/3 < 2/5) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ G n / (n:ℝ)^((1:ℝ)/3)) ∧
    Tendsto (fun n : ℕ => (G n / (n:ℝ)^((1:ℝ)/3))^q * log (n:ℝ) / (n:ℝ)^((1:ℝ)/3))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (G n / (n:ℝ)^((1:ℝ)/3)) * log (n:ℝ) / (n:ℝ)^((2:ℝ)/5))
      atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have decay {l : ℕ → ℝ} {d e : ℝ} (hde : d < e)
      (hl : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n ≤ (n:ℝ)^d) :
      Tendsto (fun n : ℕ => l n * log (n:ℝ) / (n:ℝ)^e) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hde)).tendsto_div_nhds_zero.comp hn
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hl,hn.eventually_ge_atTop 1] with n h h1
      exact div_nonneg (mul_nonneg h.1 (log_nonneg h1)) (by positivity)
    filter_upwards [hl,hn.eventually_ge_atTop 1] with n h h1
    rw [Function.comp_apply,rpow_sub (zero_lt_one.trans_le h1),div_div_eq_mul_div,mul_comm (log _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 (log_nonneg h1))
      (by positivity)
  let l := fun n : ℕ => G n / (n:ℝ)^((1:ℝ)/3)
  have hl : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n ≤ (n:ℝ)^(a-1/3) := by
    filter_upwards [hG,hn.eventually_gt_atTop 0] with n hg hp
    rw [rpow_sub hp]
    exact ⟨div_nonneg hg.1 (by positivity),div_le_div_of_nonneg_right hg.2 (by positivity)⟩
  refine ⟨hl.mono (fun _ h => h.1),decay (l := fun n => l n ^ q) ha ?_,decay ha' hl⟩
  filter_upwards [hl] with n h
  rw [rpow_mul (Nat.cast_nonneg _)]
  exact ⟨rpow_nonneg h.1 _,rpow_le_rpow h.1 h.2 hq.le⟩

end OracleCount.KernelSlope
