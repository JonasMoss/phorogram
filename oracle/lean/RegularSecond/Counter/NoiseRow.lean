module

public import RegularSecond.Spline.RhoTail

/-! # Empirical spline noise for a rough density

The row mean of the kernel q is the projection of the histogram residual.
Orthogonality and the spline inverse inequality give an additional factor J/m
in its L² norm. This controls the random part of the cross term without (S). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}


theorem row_eq (hf : UnitH1 f v) (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    rowMean (obs f) (dq J m) x = hatProj J (dev m f) x := by
  have hK : MemLp (hatKernel J x) 2 unitVol := by rw [kernel_row]; exact hatSum_memLp J _
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  have e : cross f m (hatKernel J x) = cross (hatKernel J x) m f := by
    simp only [cross, mul_comm]
  rw [dq_row hf hx, dk, ← cross_eq hm hfL hK, e, cross_eq hm hK hfL, hatProj, kerOp, ii_eq]

theorem row_sq (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m) :
    ∫ x, rowMean (obs f) (dq J m) x ^ 2 ∂obs f ≤
      F * (12 * J ^ 2 * slopeEnergy v / m ^ 4) := by
  have hv : MemLp v 2 unitVol := hf.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hd := dev_memLp hm (hf.memLp.restrict (Ioc (0:ℝ) 1))
  let u := hatProj J (dev m f)
  have hu : MemLp u 2 unitVol := hatProj_memLp hd
  have e : ∀ᵐ x ∂unitVol, u x ^ 2 = rowMean (obs f) (dq J m) x ^ 2 := by
    filter_upwards [unit_ae] with x hx
    rw [row_eq hf hm hx]
  refine (obs_le hf hF (fun _ => sq_nonneg _) (hu.integrable_sq.congr e)).trans ?_
  rw [← integral_congr_ae e]
  refine mul_le_mul_of_nonneg_left ?_ ((hf.nonneg 0).trans (hF 0))
  have orth := hatProj_orth hJ hd (hatCoef J (dev m f))
  rw [ii_eq, ← hatProj_eq hd] at orth
  change (∫ x, (dev m f x - u x) * u x ∂unitVol) = 0 at orth
  simp only [sub_mul] at orth
  have hdint : Integrable (fun x => dev m f x * u x) unitVol := hd.integrable_mul hu
  have huInt : Integrable (fun x => u x * u x) unitVol := hu.integrable_mul hu
  rw [integral_sub hdint huInt, sub_eq_zero] at orth
  let S := ∫ x, u x ^ 2 ∂unitVol
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have ec : S = cross f m u := by
    have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
    calc S = ∫ x, dev m f x * u x ∂unitVol := by simp only [orth, S, sq]
         _ = cross u m f := by rw [cross_eq hm hu hfL]; simp only [mul_comm]
         _ = _ := by simp only [cross, mul_comm]
  have h1 : ∫ x, dev m f x ^ 2 ∂unitVol ≤ 1 / m ^ 2 * slopeEnergy v := by
    rw [slopeEnergy, ii_eq]
    exact osc_sq hm hf.ftc hv
  have h2 : ∫ x, dev m u x ^ 2 ∂unitVol ≤ 1 / m ^ 2 * (12 * J ^ 2 * S) := by
    unfold S u
    rw [hatProj_eq hd]
    exact (osc_sq hm (spline_prim hJ _) (spSlope_memLp hJ _)).trans
      (mul_le_mul_of_nonneg_left (spSlope_sq hJ _) (by positivity))
  have h3 : S ^ 2 ≤ 1 / m ^ 2 * slopeEnergy v * (1 / m ^ 2 * (12 * J ^ 2 * S)) := by
    calc S ^ 2 = (cross f m u)^2 := congrArg (· ^ 2) ec
         _ ≤ _ := (int_mul_sq_le hd (dev_memLp hm hu)).trans (mul_le_mul h1 h2
           (integral_nonneg fun _ => sq_nonneg _) ((integral_nonneg fun _ => sq_nonneg _).trans h1))
  have hA : 0 < slopeEnergy v := hf.nonuniform
  change S ≤ _
  rcases hS.eq_or_lt with h0|h0
  · rw [← h0]; positivity
  · apply le_of_mul_le_mul_right _ h0
    rw [← sq]
    exact h3.trans_eq (by ring)

end OracleCount.RegularSecond.Counter
