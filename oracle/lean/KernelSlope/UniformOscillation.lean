module
public import KernelSlope.Risk
import Mathlib.Tactic

/-! # Spatial variation of the centered slope

For oracle/notes/ratio-one-general.md, §1. Differentiating the
sine series once more costs at most 128/b³, deterministically
and uniformly over all observations.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

theorem noise_bend (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    ‖deriv (slopeSum (noiseCoef f b X)) x‖ ≤ 128/b^3 := by
  obtain ⟨hs,ht⟩ := weight_power (half_pos hb) 0
  norm_num [powC] at hs ht
  rw [((noise_fast h hb X).deriv_slope x).deriv,cosSum]
  refine le_trans (tsum_of_norm_bounded (hs.mul_right 8).hasSum fun k => ?_) ?_
  · have hw : weight b k ≤ weight (b/2) k ^ 2 := by
      rw [weight_sq,weight,Real.exp_le_exp]
      nlinarith [sq_nonneg (Real.pi*k*b)]
    have hw' := weight_pos b k
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),
      noiseCoef,abs_mul,abs_of_pos hw']
    calc
      _ ≤ (Real.pi*k)^2 * (weight (b/2) k^2 * 4) * 2 := by
        gcongr
        · exact dev_abs h X k
        · exact cosB_abs k x
      _ = _ := by ring
  · rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem noise_spatial (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x y : ℝ) :
    |slopeSum (noiseCoef f b X) x - slopeSum (noiseCoef f b X) y| ≤ 128/b^3*|x-y| := by
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      DifferentiableAt ℝ (slopeSum (noiseCoef f b X)) t :=
    ((noise_fast h hb X).deriv_slope t).differentiableAt
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    hd (fun t _ => noise_bend h hb X t) (mem_univ y) (mem_univ x)

end OracleCount.KernelSlope
