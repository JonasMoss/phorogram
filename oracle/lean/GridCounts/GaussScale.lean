module
public import GridCounts.GaussProductTV
import Mathlib.Tactic

/-! # Rescaling centered normal increments

For oracle/notes/ratio-one-general.md, §5, Step 2, after (5.2). Multiplying
all centered increments by a common scalar changes each variance by the
same factor. Thus the total variation estimate is independent of cell widths.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ}

theorem normalProduct_map_scale (c : ℝ) (w : Fin k → ℝ≥0) :
    (normalProduct 0 w).map (fun z => c • z) =
      normalProduct 0 (fun i => NNReal.mk (c ^ 2) (sq_nonneg _) * w i) := by
  unfold normalProduct
  have hm := Measure.pi_map_pi (μ := fun i => gaussianReal 0 (w i))
    (f := fun _ => (c * ·)) (fun _ => by fun_prop)
  simp only [gaussianReal_map_const_mul, mul_zero] at hm
  exact hm

private lemma scale_variance_bound {t : ℝ} (ht : |t - 1| ≤ 1 / 2) :
    |t⁻¹ ^ 2 - 1| ≤ 6 * |t - 1| := by
  have ht' : 0 < t := by linarith [(abs_le.mp ht).1]
  have hi : t⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht').mpr (by linarith [(abs_le.mp ht).1])
  have hi' := inv_pos.mpr ht'
  rw [show t⁻¹ ^ 2 - 1 = t⁻¹ * (t⁻¹ + 1) * -(t - 1) by field_simp; ring,
    abs_mul, abs_neg, abs_of_pos (by positivity : 0 < t⁻¹ * (t⁻¹ + 1))]
  gcongr
  nlinarith

/-- Rescaling a centered reference path by the slope ratio. -/
theorem normalProduct_scale {w : Fin k → ℝ≥0} (hw : ∀ i, 0 < w i)
    {s σ : ℝ} (hσ : σ ≠ 0) (hs : |s / σ - 1| ≤ 1 / 2)
    {E : Set (Fin k → ℝ)} (he : MeasurableSet E) :
    |(normalProduct 0 w).real ((fun z : Fin k → ℝ => |σ / s| • z) ⁻¹' E) -
      (normalProduct 0 w).real E| ≤ 30 * √(k : ℝ) * |s / σ - 1| := by
  have hs' : s ≠ 0 := by
    intro h
    simp [h] at hs
    linarith
  let c := |σ / s|
  have hc : 0 < c := abs_pos.mpr (div_ne_zero hσ hs')
  let v (i : Fin k) := NNReal.mk (c ^ 2) (sq_nonneg _) * w i
  have hv (i : Fin k) : 0 < v i := mul_pos (show 0 < c ^ 2 by positivity) (hw i)
  have hm : Measurable (fun z : Fin k → ℝ => c • z) := by fun_prop
  rw [← map_measureReal_apply hm he, normalProduct_map_scale]
  refine (normalProduct_tv 0 hv hw he).trans ?_
  have hvar (i : Fin k) : ((v i : ℝ) - w i) / w i = (s / σ)⁻¹ ^ 2 - 1 := by
    have hwi : 0 < (w i : ℝ) := hw i
    change (c ^ 2 * (w i : ℝ) - w i) / w i = _
    rw [inv_div, show c ^ 2 = (σ / s) ^ 2 by exact sq_abs _]
    field_simp
  simp only [hvar, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (scale_variance_bound hs) 2
  rw [sq_abs] at hsq
  calc
    _ ≤ 8 * ((k : ℝ) * (6 * |s / σ - 1|) ^ 2) := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg |s / σ - 1|)]

end OracleCount.GridCone
