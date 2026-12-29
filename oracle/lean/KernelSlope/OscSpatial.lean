module
public import KernelSlope.Risk
import Mathlib.Tactic

/-! # Mesh interpolation for the centered second derivative

For oracle/notes/ratio-one-general.md, §1, estimate (1.1).
The Gaussian weight absorbs an extra factor πkb. After scaling
the second derivative by b, its spatial Lipschitz constant has
the same bound as that for the first derivative.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

theorem weight_absorb (b : ℝ) (k : ℕ) :
    Real.pi * k * b * weight b k ≤ weight (b/2) k ^ 2 := by
  let u := Real.pi * k * b
  have h : u ≤ Real.exp (u^2/4) := by
    exact le_trans (by nlinarith [sq_nonneg (u-2)]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h (weight_pos b k).le).trans_eq ?_
  rw [weight_sq,weight,← Real.exp_add]
  congr 1
  unfold u
  ring

theorem bend_deriv_bound (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    ‖b * slopeSum (fun k => -((Real.pi * k)^2 * noiseCoef f b X k)) x‖ ≤ 128/b^3 := by
  obtain ⟨hs,ht⟩ := weight_power (half_pos hb) 0
  norm_num [powC] at hs ht
  rw [slopeSum,← tsum_mul_left]
  refine le_trans (tsum_of_norm_bounded (hs.mul_right 8).hasSum fun k => ?_) ?_
  · have hk : 0 ≤ Real.pi * k := by positivity
    have hw := weight_pos b k
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hb,abs_mul,abs_neg,abs_mul,
      abs_of_nonneg hk,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),
      noiseCoef,abs_mul,abs_of_pos hw]
    calc
      _ = (Real.pi*k)^2 * (Real.pi*k*b*weight b k) *
          |empCoef X k - coef f k| * |sinB k x| := by ring
      _ ≤ (Real.pi*k)^2 * weight (b/2) k^2 * 4 * 2 := by
        gcongr
        · exact weight_absorb b k
        · exact dev_abs h X k
        · exact sinB_abs k x
      _ = _ := by ring
  · rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem bend_spatial_le (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x y : ℝ) :
    |b * deriv (slopeSum (noiseCoef f b X)) x - b * deriv (slopeSum (noiseCoef f b X)) y| ≤
      128/b^3*|x-y| := by
  let c := fun k : ℕ => -((Real.pi*k)^2 * noiseCoef f b X k)
  have hc := (noise_fast h hb X).shift 2
  have he : deriv (slopeSum (noiseCoef f b X)) = cosSum c :=
    funext fun t => ((noise_fast h hb X).deriv_slope t).deriv
  have hd (t : ℝ) : HasDerivAt (fun z => b * cosSum c z) (b * slopeSum c t) t :=
    (hc.deriv_cos t).const_mul b
  rw [he]
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd t).differentiableAt)
      (fun t _ => by rw [(hd t).deriv]; exact bend_deriv_bound h hb X t)
      (mem_univ y) (mem_univ x)

end OracleCount.KernelSlope
