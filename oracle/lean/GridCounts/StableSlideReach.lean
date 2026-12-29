module
public import GridCounts.StableSlideGrow
import Mathlib.Tactic

/-! # Choosing the time span for a long run

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
With P = longSpan d we allow (4d+1)P rival edges. For the chosen time bound Z the number of such edges divided by √Z is just t/(4d+1).
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideTime (d : ℕ) (t : ℝ) := ((4*(d:ℝ)+1)^6*2^(4*d)/t)^2

theorem slideTime_le {d : ℕ} {t : ℝ} (ht : 0 < t)
    (h : (4*(d:ℝ)+1)^6*2^(4*d) ≤ t) : slideTime d t ≤ 1 := by
  exact pow_le_one₀ (by positivity) ((div_le_one ht).mpr h)

theorem slideTime_ends {d : ℕ} {t A s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : 4*A/s ≤ 2^d) :
    slideTime d t + 4*(A/t^4)/(s/t^2) ≤ slideRange d*(2^(8*d)/t^2) := by
  have hm : 4*A/s ≤ (4*(d:ℝ)+1)^12*2^(8*d) := by
    refine ha.trans ((pow_le_pow_right₀ (by norm_num) (show d ≤ 8*d by omega)).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀
      (by linarith only [Nat.cast_nonneg (α := ℝ) d]))
  rw [show 4*(A/t^4)/(s/t^2) = (4*A/s)/t^2 by field_simp]
  unfold slideTime slideRange
  rw [div_pow,mul_pow,← pow_mul,← pow_mul,show 4*d*2=8*d by omega]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right hm (sq_nonneg t))).trans_eq (by ring)

theorem slideTime_cost {d : ℕ} {t K ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hd : K/ε ≤ d) : K*slideSpan d/√(slideTime d t) ≤ ε*t := by
  have hk : K ≤ ε*(4*(d:ℝ)+1) := by
    exact ((div_le_iff₀' he).mp hd).trans (mul_le_mul_of_nonneg_left
      (by linarith only [Nat.cast_nonneg (α := ℝ) d]) he.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (slideSpan d))) (sqrt_nonneg _)).trans_eq ?_
  unfold slideSpan longSpan slideTime
  rw [Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

end OracleCount.GridCone
