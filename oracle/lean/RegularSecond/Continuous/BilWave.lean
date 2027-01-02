module
public import RegularSecond.Continuous.Bil

/-! # Uniform wave bounds for the shifted grid

The arbitrary-width grid rescales to unit cells for the squared term.
For the product with a spline slope, integrate the wave directly over
each fixed knot interval. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

theorem cell_wav (hh : 0 < h) (hδ : 0 < δ) (a : ℝ) (j : ℤ) :
    |∫ x in cell δ 0 j, wav (1 / h * x - a / h)| ≤ h := by
  rw [cell, ← intervalIntegral.integral_of_le (by nlinarith),
    intervalIntegral.integral_comp_mul_sub wav (div_pos one_pos hh).ne', smul_eq_mul,
    one_div, inv_inv, abs_mul, abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le (Spline.wav_integral _ _)

theorem sq_wave (hh : 0 < h) (a : ℝ) (hv : MemLp v 2 volume) :
    |∫ x, v x * v x * wav (1 / h * x - a / h)| ≤
      2 * √(∫ x, Shift.dev a v h x ^ 2) * √(∫ x, v x ^ 2) := by
  have k := LineSpline.sq_wave (m := 1) one_pos (affine_memLp hh a hv)
  norm_num only [Nat.cast_one, div_one, one_mul] at k
  have e : (∫ x, v (h*x+a) * v (h*x+a) * wav x) =
      h⁻¹ * ∫ x, v x * v x * wav (1 / h * x - a / h) := by
    rw [← affine_integral hh a]
    simp_rw [affine_phase hh]
  simp_rw [affine_dev hh] at k
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hh), affine_integral hh a (fun x => Shift.dev a v h x ^ 2),
    affine_integral hh a (fun x => v x ^ 2), sqrt_mul (by positivity), sqrt_mul (by positivity)] at k
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hh)
  refine k.trans_eq ?_
  rw [mul_assoc 2, mul_mul_mul_comm (√h⁻¹) _ (√h⁻¹), mul_self_sqrt (by positivity)]
  ring

variable (M : LineSpline.Mod U v C 1) (hU : IsDom U) (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 0 < h)
include M hU hδ h1 hh

/-- **For every aligned grid.** -/
theorem wave_uniform (hal : Aligned U a) (hmδ : h ≤ δ) :
    |wave v δ (1 / h) (a / h)| ≤ 2 * √(2 * C * h) * √(∫ x, v x ^ 2) + C * δ := by
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hd := dev_memLp hδ hv
  have M' := M.step hU hδ h1
  have b1 := (sq_wave hh a hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (shift_dev_norm M hU hal hh (hmδ.trans h1)) two_pos.le) (sqrt_nonneg _))
  have b2 := (sq_wave hh a ha).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (shift_dev_norm M' hU hal hh hmδ) two_pos.le) (avg_norm hδ hv) (sqrt_nonneg _) (by positivity))
  have b3 := (cs3 hd hd (1 / h) (a / h)).trans_eq (mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _))
  have b4 := b3.trans (M.var hU hδ h1)
  have e : wave v δ (1 / h) (a / h) = ((∫ x, v x * v x * wav (1 / h * x - a / h)) - (∫ x, avg v δ 0 x * avg v δ 0 x * wav (1 / h * x - a / h)) +
      ∫ x, dev v δ x * dev v δ x * wav (1 / h * x - a / h)) / 2 := by
    have i1 := int3 hv hv (1 / h) (a / h)
    have i2 := int3 ha ha (1 / h) (a / h)
    have i4 : Integrable fun x => v x * v x * wav (1 / h * x - a / h) - avg v δ 0 x * avg v δ 0 x * wav (1 / h * x - a / h) :=
      i1.sub i2
    rw [← integral_sub i1 i2, ← integral_add i4 (int3 hd hd (1 / h) (a / h)), ← integral_div, wave]
    congr 1; ext x; simp only [dev]; ring
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have a3 := abs_le.mp b4
  rw [e, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **Step functions.** -/
theorem wave_step (a : ℝ) {G : ℤ → ℝ} (hd : MemLp (fun x => G (bin δ 0 x)) 2 volume) :
    |∫ x, v x * G (bin δ 0 x) * wav (1 / h * x - a / h)| ≤
      (√(2 * C * δ) + h / δ * √(∫ x, v x ^ 2)) * √(∫ x, G (bin δ 0 x) ^ 2) := by
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hr := dev_memLp hδ hv
  have e : ∫ x, v x * G (bin δ 0 x) * wav (1 / h * x - a / h) = (∫ x, dev v δ x * G (bin δ 0 x) * wav (1 / h * x - a / h)) +
      ∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (1 / h * x - a / h) := by
    rw [← integral_add (int3 hr hd (1 / h) (a / h)) (int3 ha hd (1 / h) (a / h))]
    congr 1; ext x; simp only [dev]; ring
  have b1 := (cs3 hr hd (1 / h) (a / h)).trans (mul_le_mul_of_nonneg_right (dev_norm M hU hδ h1) (sqrt_nonneg _))
  have b2 : |∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (1 / h * x - a / h)| ≤
      h / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    refine sum_cs (by positivity) (hasSum_cells (a := 0) hδ (int3 ha hd (1 / h) (a / h)))
      (hasSum_cells (a := 0) hδ ha.integrable_sq) (hasSum_cells (a := 0) hδ hd.integrable_sq)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
      fun j => ?_
    simp only [avg]
    set p := mass v δ 0 j / δ with hp
    rw [setIntegral_step hδ fun j x => mass v δ 0 j / δ * G j * wav (1 / h * x - a / h), integral_const_mul,
      setIntegral_step hδ fun j x => (mass v δ 0 j / δ) ^ 2, setIntegral_step hδ fun j x => G j ^ 2,
      setIntegral_const_cell hδ, setIntegral_const_cell hδ, ← sqrt_mul (by positivity), ← hp,
      show δ * p ^ 2 * (δ * G j ^ 2) = (δ * (p * G j)) ^ 2 by ring, sqrt_sq_eq_abs, abs_mul, abs_mul δ,
      abs_of_pos hδ]
    calc _ ≤ |p * G j| * h := mul_le_mul_of_nonneg_left (cell_wav hh hδ a j) (abs_nonneg _)
      _ = _ := by field_simp
  have b3 : h / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) ≤
      h / δ * (√(∫ x, v x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (avg_norm hδ hv) (sqrt_nonneg _))
      (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b1 (b2.trans b3)).trans_eq ?_)
  ring

end OracleCount.RegularSecond.Continuous
