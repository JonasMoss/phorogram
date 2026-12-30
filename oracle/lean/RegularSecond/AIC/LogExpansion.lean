module
public import Mathlib

/-! # Simultaneous expansions of training gain, forward KL and optimism
See oracle/notes/regular-ranking.md, sections 13.2 and 15.1. -/
open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

private theorem series {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1+x) - x + x^2/2| ≤ 2 * |x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ, sub_neg_eq_add] at h
  refine le_trans (b := |x|^3 / (1 - |x|)) ?_ ?_
  · convert h using 2
    ring
  · rw [div_le_iff₀ (by linarith : 0 < 1 - |x|)]
    nlinarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) 3)]

def forward (p u : ℝ) := p * log (p/u) + u - p
def reverse (p u : ℝ) := u * log (u/p) + p - u
def pearson (p u : ℝ) := (u-p)^2 / (2*p)
def cubic (p u : ℝ) := |u-p|^3 / p^2
def correction (m p u : ℝ) :=
  (u-p)*log (m*p) + (u-p)^2/p - (u-p)^3/(2*p^2)

theorem cell_bounds {p u m : ℝ} (hm : 0 < m) (hp : 0 < p) (hu : |u-p| ≤ p/2) :
    |forward p u - pearson p u| ≤ 2 * cubic p u ∧
    |reverse p u - pearson p u| ≤ 4 * cubic p u ∧
    |(u-p)*log (m*u) - correction m p u| ≤ 2 * |u-p|^4 / p^3 := by
  have hu' : 0 < u := by linarith [(abs_le.mp hu).1]
  let x := (u-p)/p
  have hx : |x| ≤ 1/2 := by
    unfold x
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  have e : 1+x = u/p := by unfold x; field_simp; ring
  have hs := series hx
  rw [e] at hs
  let r := log (u/p) - x + x^2/2
  have hr : |r| ≤ 2 * |x|^3 := hs
  have hc : cubic p u = p * |x|^3 := by
    unfold cubic x
    rw [abs_div, abs_of_pos hp]
    field_simp
  rw [hc]
  refine ⟨?_,?_,?_⟩
  · have id : forward p u - pearson p u = -(p*r) := by
      unfold forward pearson r x
      rw [show p/u = (u/p)⁻¹ by rw [inv_div], log_inv]
      field_simp
      ring
    rw [id, abs_neg, abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hr hp.le]
  · have id : reverse p u - pearson p u = u*r - p*x^3/2 := by
      unfold reverse pearson r x
      field_simp
      ring
    rw [id]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hu', abs_div, abs_mul, abs_of_pos hp, abs_pow, abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    have hle : u ≤ 3*p/2 := by linarith [(abs_le.mp hu).2]
    nlinarith [mul_le_mul_of_nonneg_left hr hu'.le,
      mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) 3),
      mul_nonneg hp.le (pow_nonneg (abs_nonneg x) 3)]
  · have id : (u-p)*log (m*u) - correction m p u = (u-p)*r := by
      unfold correction r x
      rw [log_mul hm.ne' hu'.ne', log_mul hm.ne' hp.ne', log_div hu'.ne' hp.ne']
      field_simp
      ring
    rw [id, abs_mul]
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
    unfold x
    rw [abs_div, abs_of_pos hp]
    apply le_of_eq
    ring

end OracleCount.RegularSecond.AIC.LogScore
