module
public import GridCounts.LocalImageSlope
public import GridCounts.LocalCutoff
import Mathlib.Tactic

/-! # Individual reflected images after a smooth cutoff

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Factor two
Gaussian tails out of the kernel. One absorbs the derivative factor,
the other gives the exponential decay away from the observation.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem imageSlope_tail {b r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hz : r ≤ |z|) :
    |imageSlope b z| ≤ 2 / b * Real.exp (-r^2/(8*b^2)) * gaussKernel (2*b) z := by
  have h : |z/b| * Real.exp (-(z/b)^2/4) ≤ 1 := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
    nlinarith [Real.add_one_le_exp ((z/b)^2/4),sq_nonneg (|z/b|-2),sq_abs (z/b)]
  have h' : Real.exp (-z^2/(8*b^2)) ≤ Real.exp (-r^2/(8*b^2)) := by
    have hsq : r^2 ≤ z^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
    gcongr
  have hs : gaussKernel b z = 2 * Real.exp (-(z/b)^2/4) * Real.exp (-z^2/(8*b^2)) *
      gaussKernel (2*b) z := by
    have he : Real.exp (-(z/b)^2/2) = Real.exp (-(z/b)^2/4) *
        Real.exp (-z^2/(8*b^2)) * Real.exp (-(z/(2*b))^2/2) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [gaussKernel,gaussKernel,he]
    field_simp
  have hg := gaussKernel_nonneg (mul_nonneg zero_le_two hb.le) z
  calc
    _ = 2 / b * (|z/b| * Real.exp (-(z/b)^2/4)) * Real.exp (-z^2/(8*b^2)) *
        gaussKernel (2*b) z := by
      rw [imageSlope,abs_mul,abs_neg,abs_of_nonneg (gaussKernel_nonneg hb.le _),hs,
        abs_div,abs_div,abs_of_pos hb,abs_of_pos (by positivity : 0 < b^2)]
      ring
    _ ≤ 2 / b * 1 * Real.exp (-r^2/(8*b^2)) * gaussKernel (2*b) z := by gcongr
    _ = _ := by rw [mul_one]

theorem imageSlope_tail_pair {ζ b x t : ℝ} {χ : ℝ → ℝ} (hz : 0 < ζ) (hb : 0 < b)
    (hx : x ∈ Icc ζ (1-ζ)) (ht : t ∈ Icc (0:ℝ) 1) (hc : LocalCutoff ζ x χ) (m : ℤ) :
    |imageSlope b (x-t-2*m) + imageSlope b (x+t-2*m) -
      (if m = 0 then χ t * imageSlope b (x-t) else 0)| ≤
      4 / b * Real.exp (-(ζ/8)^2/(8*b^2)) *
        (gaussKernel (2*b) (x-t-2*m) + gaussKernel (2*b) (x+t-2*m)) := by
  let L := 4 / b * Real.exp (-(ζ/8)^2/(8*b^2))
  have hL : 0 ≤ L := by unfold L; positivity
  have hfar (z : ℝ) (h : ζ/8 ≤ |z|) : |imageSlope b z| ≤ L * gaussKernel (2*b) z := by
    have hg := gaussKernel_nonneg (mul_nonneg zero_le_two hb.le) z
    refine (imageSlope_tail hb (by positivity) h).trans ?_
    unfold L
    gcongr
    norm_num
  have hp : ζ/8 ≤ |x+t-2*m| := by
    by_cases hm : m ≤ 0
    · have : (m:ℝ) ≤ 0 := by exact_mod_cast hm
      exact (by linarith [hx.1,ht.1] : ζ/8 ≤ x+t-2*m).trans (le_abs_self _)
    · have : (1:ℝ) ≤ m := by exact_mod_cast (not_le.mp hm)
      exact (by linarith [hx.2,ht.2] : ζ/8 ≤ -(x+t-2*m)).trans (neg_le_abs _)
  rw [add_sub_right_comm,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hfar _ hp))
  rcases lt_trichotomy m 0 with hm|rfl|hm
  · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    rw [ite_eq_right hm.ne,sub_zero]
    exact hfar _ ((by linarith [hx.1,ht.2] : ζ/8 ≤ x-t-2*m).trans (le_abs_self _))
  · simp only [Int.cast_zero,mul_zero,sub_zero,ite_true]
    have hg := gaussKernel_nonneg (mul_nonneg zero_le_two hb.le) (x-t)
    by_cases h : |x-t| ≤ ζ/8
    · rw [hc.near t h,one_mul,sub_self,abs_zero]
      exact mul_nonneg hL hg
    · rw [← one_sub_mul,abs_mul]
      have hc' : |1-χ t| ≤ 2 := by
        obtain ⟨hl,hr⟩ := abs_le.mp (hc.bound t)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      exact (mul_le_mul hc' (imageSlope_tail hb (by positivity) (not_le.mp h).le)
        (abs_nonneg _) zero_le_two).trans_eq (by ring)
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [ite_eq_right hm.ne',sub_zero]
    exact hfar _ ((by linarith [hx.2,ht.1] : ζ/8 ≤ -(x-t-2*m)).trans (neg_le_abs _))

end OracleCount.GridCone
