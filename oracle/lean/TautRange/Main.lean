import TautRange.Lower
import Information.BestFixed
import TautString.Risk

/-! # Bounds for the constant of the taut string

* `tautG_eq`: G = 4^(2/3)/3 · E max(W(t) - t²).
* `tautG_between`: π^(-2/3) ≤ G < (3/4)^(2/3).
* `classicalK_eq`: the upper bound is the constant of the best partition fixed before the data.

The digits of G and what they mean for histograms are in `TautRange.Digits`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString SharpRisk Information GeneralPilot Real

/-- **G is 4^{2/3}/3 times the mean of the maximum of W(t) - t².** -/
theorem tautG_eq : tautG = 4^(2/3:ℝ)/3 * ∫ p, M p ∂two := by
  rw [Z_spec.2, mean_max M_int]; ring

private theorem cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private theorem two_thirds {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^2 = x^(2/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

/-- **The constant of the taut string lies between π^(-2/3) and (3/4)^(2/3).** -/
theorem tautG_between : π^(-(2/3):ℝ) ≤ tautG ∧ tautG < (3/4:ℝ)^(2/3:ℝ) := by
  have h4 : (0:ℝ) < 4^(2/3:ℝ) := by positivity
  have hp := Real.pi_pos
  rw [Z_spec.2]
  constructor
  · have h := var_ge (a := (1/(4*π))^(1/3:ℝ)) (by positivity) (by
      rw [cube (by positivity)]; field_simp)
    rw [two_thirds (by positivity)] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h h4.le)
    rw [← Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg hp.le,
      ← Real.inv_rpow hp.le]
    congr 1; field_simp
  · have h := var_lt (b := (3/16)^(1/3:ℝ)) (by positivity) (by
      rw [cube (by norm_num)]; norm_num)
    rw [two_thirds (by norm_num)] at h
    refine (mul_lt_mul_of_pos_left h h4).trans_eq ?_
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

/-- The constant of the best partition fixed before the data is (3/4)^(2/3). -/
theorem classicalK_eq : classicalK = (3/4:ℝ)^(2/3:ℝ) := by
  have h1 : 0 ≤ classicalK := by unfold classicalK; positivity
  have h6 := cube (show (0:ℝ) ≤ 6 by norm_num)
  have h7 : (0:ℝ) < 6^(1/3:ℝ) := by positivity
  refine (pow_left_inj₀ h1 (by positivity) (three_ne_zero)).1 ?_
  rw [← Real.rpow_mul_natCast (by norm_num)]
  have : classicalK^3 = 27/(8*(6^(1/3:ℝ))^3) := by unfold classicalK; field_simp; norm_num
  rw [this, h6]; norm_num

end OracleCount.TautRange
