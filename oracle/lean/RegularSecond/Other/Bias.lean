module
public import RegularSecond.Spline.Main

/-! # The projection correction for the alternative spline criterion

Pythagoras identifies the correction exactly. Its deterministic part is the
projection of the histogram approximation error. Testing against the
projection gains another factor of the bin width. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Other

open Spline

variable {f f' : ℝ → ℝ} {m J n : ℕ} {F C α : ℝ}

/-- Theorem C uses the projection of the histogram onto continuous
linear splines with J equal cells. -/
def crit (J m : ℕ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  ∫ x, (hist (1 / m) 0 X x - hatProj J (hist (1 / m) 0 X) x) ^ 2 ∂unitVol

theorem correction_eq (hJ : 0 < J) (hm : 0 < m) (X : Fin n → ℝ) :
    |crit J m X - splineCrit J m X| =
    ∫ x, (splinePilot J X x - hatProj J (hist (1 / m) 0 X) x) ^ 2 ∂unitVol := by
  let u := hist (1 / m) 0 X
  let p := hatProj J u
  let g := splinePilot J X
  have hu : MemLp u 2 unitVol := hist_memLp hm X
  have hp : MemLp p 2 unitVol := hatProj_memLp hu
  have hg : MemLp g 2 unitVol := by unfold g; rw [pilot_eq]; exact hatSum_memLp J _
  have he : ∫ x, (u x - p x) * (g x - p x) ∂unitVol = 0 := by
    have e := hatProj_orth hJ hu (fun i => gc J X i - hatCoef J u i)
    simp only [ii_eq,hatSum_sub,← hatProj_eq hu,← pilot_eq] at e
    exact e
  have h : (∫ x, (u x - p x)^2 ∂unitVol) - (∫ x, (u x - g x)^2 ∂unitVol) =
      -(∫ x, (g x - p x)^2 ∂unitVol) := by
    have hi : Integrable (fun x => (u x - p x)^2 - (u x - g x)^2) unitVol :=
      (sq_int (hu.sub hp)).sub (sq_int (hu.sub hg))
    erw [← integral_sub (sq_int (hu.sub hp)) (sq_int (hu.sub hg)), eq_neg_iff_add_eq_zero,
        ← integral_add hi (sq_int (hg.sub hp))]
    convert (show 2 * (∫ x, (u x - p x) * (g x - p x) ∂unitVol) = 0 by rw [he,mul_zero]) using 1
    rw [← integral_const_mul]
    congr 1; ext; simp only [Pi.sub_apply]; ring
  rw [splineCrit, ii_eq, crit, h, abs_neg, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

/-- Bin averaging is self-adjoint. -/
theorem dev_pair {u w : ℝ → ℝ} (hm : 0 < m)
    (hu : MemLp u 2 unitVol) (hw : MemLp w 2 unitVol) :
    (∫ x, dev m u x * w x ∂unitVol) = cross u m w := by
  simp_rw [mul_comm (dev m u _) (w _)]
  rw [← cross_eq hm hw hu]
  unfold cross
  congr 1;ext;ring

theorem projected_bias (hf : UnitH1 f f') (hJ : 0 < J) (hm : 0 < m) :
    (∫ x, hatProj J (dev m f) x ^ 2 ∂unitVol) ≤
      12 * slopeEnergy f' * J ^ 2 / m ^ 4 := by
  let p := hatProj J (dev m f)
  have hL : MemLp f 2 unitVol := hf.memLp.restrict _
  have hd := dev_memLp hm hL
  have hP : MemLp p 2 unitVol := hatProj_memLp hd
  have e : p = hatSum J (hatCoef J (dev m f)) := hatProj_eq hd
  let S := ∫ x, p x^2 ∂unitVol
  have hS : S = cross f m p := by
    have h := hatProj_orth hJ hd (hatCoef J (dev m f))
    rw [ii_eq,← e] at h
    change (∫ x, (dev m f x - p x) * p x ∂unitVol) = 0 at h
    simp only [sub_mul, ← sq] at h
    erw [integral_sub (hd.integrable_mul hP) hP.integrable_sq, dev_pair hm hL hP] at h
    exact (sub_eq_zero.mp h).symm
  obtain ⟨v,hv,hp⟩ := hf.slopeData
  have h1 : (∫ x, dev m f x ^ 2 ∂unitVol) ≤ 1 / m ^ 2 * slopeEnergy f' := by
    simpa only [dev,slope_energy hv] using osc_sq hm hp (slope_memLp hv)
  have h2 : (∫ x, dev m p x ^ 2 ∂unitVol) ≤ 1 / m ^ 2 * (12 * J ^ 2 * S) := by
    unfold S; rw [e]
    exact (osc_sq hm (spline_prim hJ _) (spSlope_memLp hJ _)).trans
      (mul_le_mul_of_nonneg_left (spSlope_sq hJ _) (by positivity))
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have h3 : S^2 ≤ 12 * slopeEnergy f' * J ^ 2 / m ^ 4 * S := by
    calc S^2 = (cross f m p)^2 := by rw [hS]
      _ ≤ _ := (int_mul_sq_le hd (dev_memLp hm hP)).trans
          ((mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq
          (by ring))
  have hs : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  change S ≤ _
  rcases hs.eq_or_lt with h|h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h3) h

end OracleCount.RegularSecond.Other
