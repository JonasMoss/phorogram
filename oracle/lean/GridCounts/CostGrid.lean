module
public import GridCounts.CostLimits
import Mathlib.Tactic

/-! # The common grid bounds for comparing counts

For oracle/notes/ratio-one-general.md, §§3 and 5, Lemma 2 and (5.1).
Both polynomial ranges meet the grid hypothesis for the sample count
bound. The scaled cost error also becomes small enough to absorb a
term proportional to the number of bins.
-/

open Real Filter Asymptotics
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem step_grid_small {G : ℕ → ℝ} {a : ℝ} (h : SampleRegime cubeTime G)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) :
    (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime := by
  let L := fun n => G n/cubeTime n
  have hl : Tendsto L atTop atTop := h.fine
  have ho := (isBigO_refl (fun n => L n ^ ((4:ℝ)/5)) atTop).mul_isLittleO
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp_tendsto hl)
  refine ho.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩)
  filter_upwards [hl.eventually_gt_atTop 0,h.root,hG,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn ht hg hn'
  change ‖L n ^ ((4:ℝ)/5) * L n ^ ((1:ℝ)/5)‖ ≤ 1 * ‖cubeTime n‖
  rw [← rpow_add hn,show (4:ℝ)/5+1/5 = 1 by norm_num,rpow_one,one_mul,
    norm_of_nonneg hn.le,norm_of_nonneg ht.le]
  refine (div_le_iff₀ ht).mpr (hg.trans ?_)
  rw [cubeTime,← Real.rpow_add (zero_lt_one.trans_le hn')]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

theorem step_small_price {G : ℕ → ℝ} {a A : ℝ} (h : SampleRegime cubeTime G)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) (hA : 0 ≤ A) (H : ℝ) :
    ∀ᶠ n in atTop, H*(G n/cubeTime n)*
      stepRate (G n/cubeTime n) 1 (log (n:ℝ)/cubeTime n) (stepOmega A n) ≤ 1/2 := by
  have hl := h.fine.eventually_ge_atTop 1
  have ht := (stepRate_two_grid hA ha hG hl (fun _ => 1)).const_mul H
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [mul_assoc]
  exact le_of_lt hn

end OracleCount.GridCone
