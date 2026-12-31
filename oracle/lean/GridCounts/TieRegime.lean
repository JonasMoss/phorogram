module
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Consequences of the logarithmic grid condition

For oracle/notes/ratio-one-general.md, §§1 and 5, Steps 3a and 4.
The reciprocal natural mesh is eventually at most the cube-root time.
This suffices for the many-observations condition and the maximal
count estimate.
-/

open Real Filter Asymptotics
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Λ G : ℕ → ℝ} {q : ℝ}

theorem log_grid_limit (hq : 1 ≤ q) (hΛ : Tendsto Λ atTop atTop)
    (hu : Tendsto (fun n : ℕ => Λ n ^ q * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0)) :
    Tendsto (fun n => Λ n/cubeTime n) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hΛ.eventually_ge_atTop 1] with n hl
    exact div_nonneg (zero_le_one.trans hl) (by unfold cubeTime; positivity)
  filter_upwards [hΛ.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hl hlog
  change 1 ≤ log (n:ℝ) at hlog
  have hpow : Λ n ≤ Λ n ^ q := Real.self_le_rpow_of_one_le hl hq
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hpow.trans (le_mul_of_one_le_right (zero_le_one.trans (hl.trans hpow)) hlog))
    (by unfold cubeTime; positivity)

theorem tie_grid_limit (hΛ : Tendsto Λ atTop atTop)
    (hu : Tendsto (fun n : ℕ => Λ n ^ ((17:ℝ)/5) * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0)) :
    Tendsto (fun n => Λ n/cubeTime n) atTop (𝓝 0) :=
  log_grid_limit (by norm_num : (1:ℝ) ≤ 17/5) hΛ hu

theorem log_grid_regime (hq : 1 ≤ q) (hfine : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^q * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) :
    SampleRegime cubeTime G := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hpos := ht.eventually_gt_atTop 0
  have hg : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [hpos,hfine.eventually_gt_atTop 0] with n ht' hf
    exact (div_pos_iff_of_pos_right ht').mp hf
  refine ⟨Eventually.of_forall cubeTime_cube,hpos,hg,hfine,tendsto_atTop_mono' _ ?_ ht⟩
  filter_upwards [hpos,hg,(log_grid_limit hq hfine hu).eventually (gt_mem_nhds zero_lt_one)]
    with n ht' hg' hs
  have h := (div_lt_iff₀ ht').mp ((div_lt_one ht').mp hs)
  apply (le_div_iff₀ hg').mpr
  exact (mul_le_mul_of_nonneg_left h.le ht'.le).trans_eq (by rw [← cubeTime_cube n]; ring)

theorem tie_regime (hfine : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) :
    SampleRegime cubeTime G :=
  log_grid_regime (by norm_num : (1:ℝ) ≤ 17/5) hfine hu

theorem log_grid_small (hq : 1 ≤ q) (hg : SampleRegime cubeTime G)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^q * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) :
    (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime := by
  let L := fun n => G n/cubeTime n
  have hl : Tendsto L atTop atTop := hg.fine
  have ho := (isBigO_refl (fun n => L n ^ ((4:ℝ)/5)) atTop).mul_isLittleO
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp_tendsto hl)
  refine ho.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩)
  filter_upwards [hl.eventually_gt_atTop 0,hg.root,
    (log_grid_limit hq hl hu).eventually (gt_mem_nhds zero_lt_one)] with n hn ht hs
  change ‖L n ^ ((4:ℝ)/5) * L n ^ ((1:ℝ)/5)‖ ≤ 1 * ‖cubeTime n‖
  rw [← rpow_add hn,show (4:ℝ)/5+1/5 = 1 by norm_num,rpow_one,one_mul,
    norm_of_nonneg hn.le,norm_of_nonneg ht.le]
  exact ((div_lt_one ht).mp hs).le

theorem tie_grid_small (hg : SampleRegime cubeTime G)
    (hu : Tendsto (fun n : ℕ => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) :
    (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime :=
  log_grid_small (by norm_num : (1:ℝ) ≤ 17/5) hg hu

end OracleCount.GridCone
