module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The range up to c = 1/12 in oracle/notes/count-optimism.md, section 6.
The drawup count, trial cost and convex minorant comparison are paper inputs. -/
open Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.CountRange

/-- One bin of rescaled length x = c ℓ. -/
theorem long_bin (x c : ℝ) (hx : 0 ≤ x) :
    x ≤ 16*c + x^3/432 + (8-16*c)*(if 16*c ≤ x then 1 else 0) := by
  split
  · nlinarith [mul_nonneg (sq_nonneg (x-12)) (show 0 ≤ x+24 by linarith)]
  · linarith [pow_nonneg hx 3]

def tail (q : ℝ) := (27/4) / (exp (8*q/27) - 1 - 8*q/27)

private theorem lower (m : ℕ) :
    (1+4/27+(4/27:ℝ)^2/2+(4/27:ℝ)^3/6)^m ≤ exp (m*(4/27)) := by
  rw [exp_natCast_mul]
  apply pow_le_pow_left₀ (by norm_num)
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4/27) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem single_tail : tail 18 < (27/4)/199 := by
  have h18 : 199 < exp (8*18/27) - 1 - 8*18/27 := by
    have h := lower 36
    norm_num at h
    linarith
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) h18

theorem noise_tail : (15 * tail 18 + tail 11)/16 < 52/1000 := by
  have h11 : 21.6 < exp (8*11/27) - 1 - 8*11/27 := by
    have h := lower 22
    norm_num at h
    linarith
  have t11 : tail 11 < (27/4)/21.6 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h11
  linarith [single_tail]

theorem trial (v : ℝ) (hv : 49/50 ≤ v) :
    57/16 - √6 * (2/√π - 1/8) * v ≤ 6/5 := by
  have hπ : √π ≤ 16/9 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have hp : 1 ≤ 2/√π - 1/8 := by
    have h : 9/8 ≤ 2/√π := (le_div_iff₀ (sqrt_pos.mpr pi_pos)).mpr (by linarith)
    linarith
  have h6 : 61/25 ≤ √6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h : 61/25 ≤ √6 * (2/√π - 1/8) :=
    h6.trans (le_mul_of_one_le_right (sqrt_nonneg _) hp)
  linarith [mul_le_mul h hv (by norm_num) (by linarith)]

/-- The limsups of mean squared bias b and mean noise ν are per unit length.
The liminf j counts bins of length at least 16 per unit length. -/
theorem count_bound (c b ν j v : ℝ) (hc : 0 < c) (hmax : c ≤ 1/12)
    (hj : 0 ≤ j) (hv : 49/50 ≤ v)
    (hlength : c ≤ 16*c^2/6 + b/36 + (8-16*c)*j)
    (hnoise : ν ≤ 3*c - 7*j + (15 * tail 18 + tail 11)/16)
    (hfit : b ≤ (57/16 - √6 * (2/√π - 1/8) * v)*c + ν + 16/125*b + 1.329*(5/2)*c) :
    b + ν < 99/100 := by
  have ht := mul_le_mul_of_nonneg_right (trial v hv) hc.le
  have he := noise_tail
  by_cases h : c ≤ 1/16
  · linarith
  · have h1 : (8-16*c)*j ≤ 7*j := mul_le_mul_of_nonneg_right (by linarith) hj
    have h2 : 16*c^2/6 ≤ 2*c/9 := by nlinarith
    linarith

#print axioms count_bound
#print axioms long_bin

end OracleCount.HistogramAIC.CountRange
