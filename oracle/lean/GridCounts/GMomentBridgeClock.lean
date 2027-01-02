module
public import GridCounts.CostData
import Mathlib.Tactic

/-! # Removing the linear part of the empirical bridge

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
The empirical bridge correction is affine in probability time. Replacing
the clock by its tangent at the left endpoint leaves a quadratic error.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {f : ℝ → ℝ} {l r D R T : ℝ}

theorem moment_clock (hf : H1Density f) (hd : BoundedSlope 0 1 D f)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |probClock f r - probClock f l - (r-l)*f l| ≤ D*(r-l)^2 := by
  have hbound (t : ℝ) (ht : t ∈ uIoc l r) : ‖ext f t - f l‖ ≤ D*(r-l) := by
    rw [uIoc_of_le hlr] at ht
    have ht1 := ht.2.trans hr
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f ht.1
      (hd.cont.mono (Icc_subset_Icc hl ht1)) (hd.diff.mono (Ioo_subset_Ioo hl ht1))
    have hb := hd.bound z (Ioo_subset_Ioo hl ht1 hz)
    rw [he,abs_div,abs_of_pos (sub_pos.mpr ht.1),div_le_iff₀ (sub_pos.mpr ht.1)] at hb
    rw [Real.norm_eq_abs,ext_eq (show t ∈ Icc (0:ℝ) 1 from ⟨hl.trans ht.1.le,ht1⟩)]
    exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 l) hd.nonneg)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [intervalIntegral.integral_sub (hf.dens.cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hlr)] at h
  rw [probClock,probClock,prim_sub hf.dens.cont]
  exact h.trans_eq (by ring)

theorem moment_clock_scaled (hf : H1Density f) (hd : BoundedSlope 0 1 D f)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (ht : 1 ≤ T) (hw : T*(r-l) ≤ 2*R)
    {B w : ℝ} (hb : 0 ≤ B) (hz : |w| ≤ 2*B) :
    |√T*w*(probClock f r - probClock f l - (r-l)*f l)| ≤ 8*D*R^2*(B/T) := by
  have ht' := zero_lt_one.trans_le ht
  have hD := hd.nonneg
  have hT : √T ≤ T := (Real.sqrt_le_iff.mpr ⟨ht'.le,le_self_pow₀ ht (by decide)⟩)
  have hlen := (le_div_iff₀' ht').mpr hw
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (mul_le_mul hT hz (abs_nonneg _) ht'.le)
    (moment_clock hf hd hl hlr hr) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ T*(2*B)*(D*(2*R/T)^2) := by
      have := sub_nonneg.mpr hlr
      gcongr
    _ = _ := by field_simp; ring

end OracleCount.GridCone
