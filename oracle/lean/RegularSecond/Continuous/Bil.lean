module
public import RegularSecond.Continuous.BilAffine

/-! # The bilinear expansion for a grid of arbitrary width and origin -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

def crossAt (a : ℝ) (f : ℝ → ℝ) (h : ℝ) (e : ℝ → ℝ) : ℝ :=
  ∫ x, f x * Shift.dev a e h x

theorem affine_phase (hh : 0 < h) (a x : ℝ) : 1 / h * (h * x + a) - a / h = x := by
  field_simp
  ring

theorem affine_cross (hh : 0 < h) (a : ℝ) (hf : MemLp f 2 volume) (he : MemLp e 2 volume) :
    (∫ x, dev (fun t => f (h*t+a)) 1 x * dev (fun t => e (h*t+a)) 1 x) =
      h⁻¹ * crossAt a f h e := by
  have key := cross_eq one_pos (affine_memLp hh a hf) (affine_memLp hh a he)
  rw [cross] at key
  rw [key, crossAt, ← affine_integral hh a]
  simp_rw [affine_dev hh]

private theorem slope_sq (hh : 0 < h) (a : ℝ) (w : ℝ → ℝ) :
    ∫ x, (h * w (h*x+a)) ^ 2 = h * ∫ x, w x ^ 2 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, affine_integral hh a (fun x => w x ^ 2)]
  field_simp

theorem bil (H : H1 U f v) (H' : H1 U e w) (hU : IsDom U) (hh : 0 < h) (ha : Aligned U a) :
    |crossAt a f h e - h ^ 2 * ∫ x, v x * w x * saw (1 / h * x - a / h)| ≤
      2 * h ^ 2 * (√(∫ x, Shift.dev a v h x ^ 2) * √(∫ x, w x ^ 2)) := by
  have h2 := LineSpline.bil (affine_h1 H hU hh ha) (affine_h1 H' hU hh ha) hU
    (m := 1) one_pos
  norm_num only [Nat.cast_one, one_pow, div_one, one_mul] at h2
  have he (x : ℝ) : dev (fun t => h * v (h*t+a)) 1 x = h * Shift.dev a v h (h*x+a) := by
    rw [← affine_dev hh]
    exact Shift.dev_smul 0 h (fun t => v (h*t+a)) 1 x
  have h3 : (∫ x, h * v (h*x+a) * (h * w (h*x+a)) * saw x) =
      h * ∫ x, v x * w x * saw (1 / h * x - a / h) := by
    let F := fun x => v x * w x * saw (1 / h * x - a / h)
    have hh' : h * (∫ x, F x) = h ^ 2 * ∫ x, F (h*x+a) := by
      rw [affine_integral hh a]; field_simp
    change _ = h * ∫ x, F x
    rw [hh', ← integral_const_mul]
    congr 1
    ext x
    unfold F
    rw [affine_phase hh]
    ring
  simp_rw [he] at h2
  rw [affine_cross hh a H.sq H'.sq, h3, slope_sq hh a (Shift.dev a v h), slope_sq hh a w,
    sqrt_mul hh.le, sqrt_mul hh.le] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 hh.le
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, mul_sub, mul_inv_cancel_left₀ hh.ne', ← mul_assoc,
    ← pow_two] at h4
  refine h4.trans_eq ?_
  rw [mul_mul_mul_comm (√h) _ (√h), mul_self_sqrt hh.le]
  ring

end OracleCount.RegularSecond.Continuous
