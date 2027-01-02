module
public import GridCounts.VisitExample
import Mathlib.Tactic

/-! # Integer grids in the two ranges of the count theorems

For oracle/notes/ratio-one-general.md, §§1 and 3. Rounding n^a
down preserves the fine mesh and large cell sample sizes. The
upper bound a ≤ 2/3 allows comparison with the grid in Lemma 2.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

def floorPowerGrid (a : ℝ) (n : ℕ) : ℝ := ⌊(n:ℝ)^a⌋₊

variable {a : ℝ}

theorem floorPowerGrid_le (a : ℝ) (n : ℕ) :
    0 ≤ floorPowerGrid a n ∧ floorPowerGrid a n ≤ (n:ℝ)^a :=
  ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩

theorem floorPowerGrid_le_visit (ha : a ≤ 2/3) :
    ∀ᶠ n in atTop, floorPowerGrid a n ≤ visitGrid n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn
  apply Nat.cast_le.mpr
  apply Nat.floor_mono
  rw [cubeTime,← rpow_mul_natCast (by positivity)]
  apply rpow_le_rpow_of_exponent_le hn
  norm_num
  linarith

theorem power_sample_regime (ha : 1/3 < a) (ha' : a ≤ 2/3) :
    SampleRegime cubeTime (floorPowerGrid a) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (tendsto_rpow_atTop (show 0 < a by linarith)).comp hn
  have hp : ∀ᶠ n in atTop, 0 < floorPowerGrid a n := by
    filter_upwards [ht.eventually_ge_atTop 1] with n h
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr h)
  refine ⟨integer_sample_regime.cube,integer_sample_regime.root,hp,?_,?_⟩
  · have hl := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp hn
    refine tendsto_atTop_mono' _ ?_ (hl.atTop_mul_const (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hn.eventually_gt_atTop 0,ht.eventually_ge_atTop 2] with n h h2
    change 2 ≤ (n:ℝ)^a at h2
    rw [Function.comp_apply,rpow_sub h,mul_comm,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold floorPowerGrid
    linarith [Nat.lt_floor_add_one ((n:ℝ)^a)]
  · refine tendsto_atTop_mono' _ ?_ integer_sample_regime.many
    filter_upwards [hp,floorPowerGrid_le_visit ha'] with n h hle
    exact div_le_div_of_nonneg_left (by positivity) h hle

theorem power_sample_small (ha : 1/3 < a) (ha' : a ≤ 2/3) :
    (fun n => (floorPowerGrid a n/cubeTime n)^((4:ℝ)/5)*log (floorPowerGrid a n/cubeTime n))
      =o[atTop] cubeTime := by
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1,?_⟩) integer_sample_small
  filter_upwards [floorPowerGrid_le_visit ha',integer_sample_regime.root,
    (power_sample_regime ha ha').fine.eventually_ge_atTop 1] with n hg ht hl
  have h := div_le_div_of_nonneg_right hg ht.le
  have h1 := zero_lt_one.trans_le hl
  have hlog := log_nonneg hl
  have hlog' := log_nonneg (hl.trans h)
  dsimp
  rw [one_mul,abs_of_nonneg (mul_nonneg (rpow_nonneg h1.le _) hlog),
    abs_of_nonneg (mul_nonneg (rpow_nonneg (h1.le.trans h) _) hlog')]
  exact mul_le_mul (rpow_le_rpow h1.le h (by norm_num)) (log_le_log h1 h) hlog
    (rpow_nonneg (h1.le.trans h) _)

end OracleCount.GridCone
