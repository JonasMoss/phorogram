module

public import RateLadder.Sobolev
public import TailCounts.Examples
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The densities of TailCounts.Examples are smooth and in H¹(ℝ) -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

/-- 1/(s (log s)^p), p > 1. -/
theorem powerDensity_nice {p : ℝ} (hp : 1 < p) : NiceDensity (powerDensity p) := by
  have he {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  have he1 {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  rw [powerDensity_eq]
  refine (powerGen hp).nice (g' := fun y => -p * y ^ (-p - 1)) (C := p)
    (fun m y hy => Real.contDiffAt_rpow_const_of_ne (he hy).ne')
    (fun y hy => Real.hasDerivAt_rpow_const (Or.inl (he hy).ne'))
    (fun y hy => ((Real.continuousAt_rpow_const _ _ (Or.inl (he hy).ne')).const_mul _).continuousWithinAt)
    fun y hy => ?_
  have h1 : 0 < y ^ (-p - 1) := Real.rpow_pos_of_pos (he hy) _
  rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < p), abs_of_pos h1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (he1 hy) (by linarith))
    (by linarith)

/-- 1/(s log s (log log s)²). -/
theorem logDensity_nice : NiceDensity logDensity := by
  have he {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  have he1 {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  have hl {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ Real.log y := (Real.le_log_iff_exp_le (he hy)).mpr hy
  have hpos {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y * Real.log y ^ 2 :=
    mul_pos (he hy) (pow_pos (one_pos.trans_le (hl hy)) 2)
  rw [logDensity_eq]
  refine logGen.nice (g' := fun y => -(Real.log y ^ 2 + 2 * Real.log y) / (y * Real.log y ^ 2) ^ 2)
    (C := 3) (fun m y hy => contDiffAt_const.div
      (contDiffAt_id.mul ((contDiffAt_id.log (he hy).ne').pow 2)) (hpos hy).ne')
    (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · have h0 := he hy
    have h1 := ((hasDerivAt_id y).mul ((Real.hasDerivAt_log h0.ne').pow 2)).inv (hpos hy).ne'
    have : (fun y : ℝ => 1 / (y * Real.log y ^ 2)) = fun y => (y * Real.log y ^ 2)⁻¹ :=
      funext fun y => one_div _
    rw [this]
    refine h1.congr_deriv ?_
    have h2 : Real.log y ≠ 0 := by linarith [hl hy]
    simp only [Pi.mul_apply, Pi.pow_apply, id, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    field_simp
  · have h1 := Real.continuousAt_log (he hy).ne'
    exact ((((h1.pow 2).add (h1.const_mul 2)).neg).div
      ((continuousAt_id.mul (h1.pow 2)).pow 2) (pow_pos (hpos hy) 2).ne').continuousWithinAt
  · have h0 := hpos hy
    have h1 := hl hy
    have h2 := he1 hy
    have h3 : 0 ≤ Real.log y ^ 2 + 2 * Real.log y := by positivity
    rw [abs_div, abs_neg, abs_of_nonneg h3, abs_of_pos (pow_pos h0 2), mul_one_div,
      div_le_div_iff₀ (pow_pos h0 2) h0]
    have h4 : Real.log y ^ 2 + 2 * Real.log y ≤ 3 * (y * Real.log y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log y))]
    nlinarith [mul_le_mul_of_nonneg_right h4 h0.le]

end OracleCount
