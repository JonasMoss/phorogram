module
public import RegularSecond.Parity.KernelHat

/-! # Finite local bounds on the kernel slope

Seven reproduction equations suffice. A uniform bound at the two
outer knots gives enough control of the inward slopes to separate
even and odd inverse widths. This also handles the half-line boundary. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {k : ℝ → ℝ → ℝ} {h δ x y z : ℝ} {j : ℤ}

private theorem discrete (a : ℤ → ℝ) (hb : ∀ l : ℤ, -4 ≤ l → l ≤ 4 → |a l| ≤ 4)
    (he : ∀ l : ℤ, -3 ≤ l → l ≤ 3 →
      a (l-1) + 4*a l + a (l+1) = if l = 0 then 6 else 0) :
    2 ≤ a 0 - a (-1) ∧ a 0 - a (-1) ≤ 12/5 ∧
    2 ≤ a 0 - a 1 ∧ a 0 - a 1 ≤ 12/5 := by
  obtain ⟨e1,e2⟩ := abs_le.mp (hb (-4) (by norm_num) (by norm_num))
  obtain ⟨e3,e4⟩ := abs_le.mp (hb 4 (by norm_num) (by norm_num))
  have h1 := he (-3) (by norm_num) (by norm_num)
  have h2 := he (-2) (by norm_num) (by norm_num)
  have h3 := he (-1) (by norm_num) (by norm_num)
  have h4 := he 0 (by norm_num) (by norm_num)
  have h5 := he 1 (by norm_num) (by norm_num)
  have h6 := he 2 (by norm_num) (by norm_num)
  have h7 := he 3 (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem bounds (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hd : 0 < δ) (hz : z = j*δ) (hp : 4*δ < z) :
    2 ≤ δ * (k z z - k (z-δ) z) ∧ δ * (k z z - k (z-δ) z) ≤ 12/5 ∧
    2 ≤ δ * (k z z - k (z+δ) z) ∧ δ * (k z z - k (z+δ) z) ≤ 12/5 := by
  let a (l : ℤ) := δ * k (z+l*δ) z
  have pos (l : ℤ) (hl : -4 ≤ l) : 0 < z+l*δ := by
    have hl' : (-4:ℝ) ≤ l := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right hl' hd.le]
  have hZ := positive P (show 0 < z by linarith)
  have hb (l : ℤ) (hl : -4 ≤ l) (_ : l ≤ 4) : |a l| ≤ 4 := by
    have h := (ker_cut P hd H).sup P.dom hd (z+l*δ) z
    rw [cut_in (positive P (pos l hl)) hZ,le_div_iff₀ hd,mul_comm] at h
    simpa only [a,abs_mul,abs_of_pos hd] using h
  have he (l : ℤ) (hl : -3 ≤ l) (_ : l ≤ 3) :
      a (l-1) + 4*a l + a (l+1) = if l = 0 then 6 else 0 := by
    have e : z+l*δ = ((j+l:ℤ):ℝ)*δ := by rw [hz];push_cast;ring
    have hx : δ < z+l*δ := by
      have hl' : (-3:ℝ) ≤ l := by exact_mod_cast hl
      linarith [mul_le_mul_of_nonneg_right hl' hd.le]
    have h := equation P H hd e hx hZ
    rw [show z+l*δ-δ = z+((l-1:ℤ):ℝ)*δ by push_cast;ring,
        show z+l*δ+δ = z+((l+1:ℤ):ℝ)*δ by push_cast;ring] at h
    refine h.trans ?_
    by_cases h0 : l = 0
    · simp [h0]
    · have h1 : (1:ℝ) ≤ |(l:ℝ)| := by
        rcases lt_or_gt_of_ne h0 with h|h
        · exact le_abs.mpr (Or.inr (by exact_mod_cast (show 1 ≤ -l by omega)))
        · exact le_abs.mpr (Or.inl (by exact_mod_cast h))
      rw [ite_eq_right h0,max_eq_left, mul_zero]
      rw [sub_nonpos, one_le_div hd, show z-(z+l*δ) = -(l*δ) by ring, abs_neg,abs_mul,abs_of_pos hd]
      exact le_mul_of_one_le_left hd.le h1
  simpa only [a,mul_sub,Int.cast_zero,Int.cast_one,Int.cast_neg,zero_mul,add_zero,one_mul,
    neg_mul,← sub_eq_add_neg] using discrete a hb he

theorem drop_bound (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hd : 0 < δ) (hz : z = j*δ) (hp : 4*δ < z) (hy : |y-z| ≤ δ) :
    2 * |y-z| ≤ δ^2 * (k z z - k y z) ∧
    δ^2 * (k z z - k y z) ≤ 12/5 * |y-z| := by
  obtain ⟨h1,h2,h3,h4⟩ := bounds P H hd hz hp
  have hs := H.spline z (P.sub (positive P (by linarith)))
  rcases le_total y z with h|h
  · have e := left_linear P hd hz (by linarith) hs
      (show y ∈ Icc (z-δ) z from ⟨by linarith [(abs_le.mp hy).1],h⟩)
    have e' : δ^2 * (k z z - k y z) = δ * (k z z - k (z-δ) z) * |y-z| := by
      rw [e, abs_of_nonpos (sub_nonpos.mpr h)];field_simp;ring
    rw [e']
    exact ⟨mul_le_mul_of_nonneg_right h1 (abs_nonneg _),
      mul_le_mul_of_nonneg_right h2 (abs_nonneg _)⟩
  · have e := right_linear P hd hz (by linarith) hs
      (show y ∈ Icc z (z+δ) from ⟨h,by linarith [(abs_le.mp hy).2]⟩)
    have e' : δ^2 * (k z z - k y z) = δ * (k z z - k (z+δ) z) * |y-z| := by
      rw [e, abs_of_nonneg (sub_nonneg.mpr h)];field_simp;ring
    rw [e']
    exact ⟨mul_le_mul_of_nonneg_right h3 (abs_nonneg _),
      mul_le_mul_of_nonneg_right h4 (abs_nonneg _)⟩

end OracleCount.RegularSecond.Parity
