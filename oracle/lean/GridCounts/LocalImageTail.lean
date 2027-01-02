module
public import GridCounts.LocalImageTailPoint
public import GridCounts.LocalImages
import Mathlib.Tactic

/-! # The reflected Gaussian slope differs little from the cutoff score

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Subtract the
cutoff contribution from image zero. Bound the remaining series
by a multiple of the reflected kernel at twice the bandwidth.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem local_image_tail {ζ b x t : ℝ} {χ : ℝ → ℝ} (hz : 0 < ζ) (hb : 0 < b) (h1 : 2*b ≤ 1)
    (hx : x ∈ Icc ζ (1-ζ)) (ht : t ∈ Icc (0:ℝ) 1) (hc : LocalCutoff ζ x χ) :
    |(∑' m : ℤ, (imageSlope b (x-t-2*m) + imageSlope b (x+t-2*m))) -
      χ t * imageSlope b (x-t)| ≤ 1000 / b^2 * Real.exp (-(ζ/8)^2/(8*b^2)) := by
  have hb' : 0 < 2*b := by positivity
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hz.le.trans hx.1,by linarith [hx.2]⟩
  have hk : refKernel (2*b) x t ≤ 12 / (2*b) := by
    refine (refKernel_le hb' h1 hx' ht).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg _)) (by positivity))
  let L := 4 / b * Real.exp (-(ζ/8)^2/(8*b^2))
  have hL : 0 ≤ L := by unfold L; positivity
  have hs := (imageSlope_summable hb (x-t)).add (imageSlope_summable hb (x+t))
  have he := hasSum_ite_eq (0:ℤ) (χ t * imageSlope b (x-t))
  calc
    _ ≤ L * refKernel (2*b) x t := by
      rw [← (hs.hasSum.sub he).tsum_eq,← Real.norm_eq_abs]
      have e1 (m : ℤ) : x - (t + 2*m) = x-t-2*m := by ring
      have e2 (m : ℤ) : x - (-t + 2*m) = x+t-2*m := by ring
      simp only [refKernel,e1,e2]
      refine tsum_of_norm_bounded (((images_summable hb' (x-t)).add
        (images_summable hb' (x+t))).hasSum.mul_left L) fun m => ?_
      rw [Real.norm_eq_abs]
      exact imageSlope_tail_pair hz hb hx ht hc m
    _ ≤ L * (12/(2*b)) := mul_le_mul_of_nonneg_left hk hL
    _ = 24 / b^2 * Real.exp (-(ζ/8)^2/(8*b^2)) := by unfold L; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end OracleCount.GridCone
