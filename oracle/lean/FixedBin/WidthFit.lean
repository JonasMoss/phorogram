module

public import FixedBin.Floor
import Mathlib.Tactic

/-! Existence for the shrinking width floors of oracle/note/fixed-bin/README.md, “Setting”. -/

open Real Filter Topology MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- Clamping the countable candidates to the width interval includes even
irrational endpoints. This works also for the singleton interval at w = 1/2. -/
theorem exists_fitsOn {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) :
    ∃ T : Data n → ℝ, FitsOn w T :=
  exists_fit_interval hw hw' (δ := 1 / (n:ℝ)) (by positivity)

theorem exists_fitsWidths {w : ℕ → ℝ} (hw : Widths w) : ∃ T, FitsWidths w T := by
  have fitAt (n : ℕ) (hn : 1 ≤ n) : ∃ T : Data n → ℝ, FitsOn (w n) T :=
    exists_fitsOn hn (hw.feasible n hn).1 (hw.feasible n hn).2
  refine ⟨fun n => if hn : 1 ≤ n then (fitAt n hn).choose else fun _ => first, ?_, ?_⟩
  · intro n
    split
    · exact (fitAt n ‹1 ≤ n›).choose_spec.1
    · exact measurable_const
  intro n hn
  rw [dite_eq_left hn]
  exact (fitAt n hn).choose_spec

def exampleWidth (n : ℕ) := (1/2:ℝ) * (n:ℝ)^(-(1/4:ℝ))

theorem exampleWidth_spec : Widths exampleWidth where
  feasible n hn := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold exampleWidth
    exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
      (rpow_le_one_of_one_le_of_nonpos hn' (by norm_num))⟩
  vanishes := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop
    unfold exampleWidth
    simpa only [mul_zero, Function.comp_apply] using h.const_mul (1/2:ℝ)
  slow := by
    have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop
    apply (h.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (1/2:ℝ) * (n:ℝ)^(1/4:ℝ) = _
    rw [exampleWidth, sqrt_eq_rpow, mul_left_comm, ← rpow_add (by positivity : (0:ℝ) < n)]
    norm_num

end OracleCount.FixedBin
