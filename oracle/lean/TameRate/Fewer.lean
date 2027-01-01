import TameRate.Order

/-! # Mₙ for fewer observations

If n falls by a factor c, then Mₙ grows at most by c^(2/3). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {m n : ℕ}

/-- **Mₙ for fewer observations.** -/
theorem M_le (h : L2Dens f) (hm : 0 < m) (hmn : m ≤ n) : M f m ≤ ((n:ℝ)/m)^(2/3:ℝ) * M f n := by
  have hS := Infinite.cut_sDens h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have h1 : (1:ℝ) ≤ (n:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmn)
  have h2 : 1 ≤ ((n:ℝ)/m)^(2/3:ℝ) := Real.one_le_rpow h1 (by norm_num)
  rw [← M_cut f m, ← M_cut f n, M, M, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (low_int hS _ _ _) ((low_int hS _ _ _).const_mul _) fun x _ => ?_
  rw [low, low, mul_min_of_nonneg _ _ (by positivity)]
  refine min_le_min (le_mul_of_one_le_left (sq_nonneg _) h2) (le_of_eq ?_)
  rw [← mul_assoc, Real.div_rpow hn'.le hm'.le, Real.rpow_neg hm'.le, Real.rpow_neg hn'.le]
  field_simp

end OracleCount.TameRate
