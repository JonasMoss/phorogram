module

public import PseudoRegular.WindowBand
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- The triangular correction at a nonnegative integer lag. -/
def tent (x : ℝ) (d : ℕ) := x * max 0 (1 - (d:ℝ)*x)

private theorem midpoint_sq {x : ℝ} (hx : 0 < x) (s : ℝ) :
    3*x*(max 0 s)^2 ≤ (max 0 (s+x/2))^3 - (max 0 (s-x/2))^3 := by
  by_cases hs : s ≤ 0
  · rw [max_eq_left hs, max_eq_left (by linarith : s-x/2 ≤ 0)]
    simp
  have hs' := le_of_not_ge hs
  rw [max_eq_right hs', max_eq_right (by linarith : 0 ≤ s+x/2)]
  rcases le_total (s-x/2) 0 with h|h
  · rw [max_eq_left h]
    linarith [show 0 ≤ x*s*(x-2*s) from mul_nonneg (by positivity) (by linarith),
      show 0 ≤ x^3 by positivity, show 0 ≤ s^3 by positivity]
  rw [max_eq_right h]
  linarith [show 0 ≤ x^3 by positivity]

private theorem midpoint {x : ℝ} (hx : 0 < x) (s : ℝ) :
    2*x*max 0 s ≤ (max 0 (s+x/2))^2 - (max 0 (s-x/2))^2 := by
  by_cases hs : s ≤ 0
  · rw [max_eq_left hs, max_eq_left (by linarith : s-x/2 ≤ 0)]
    simp
  have hs' := le_of_not_ge hs
  rw [max_eq_right hs', max_eq_right (by linarith : 0 ≤ s+x/2)]
  rcases le_total (s-x/2) 0 with h|h
  · rw [max_eq_left h]
    linarith [sq_nonneg (s-x/2)]
  rw [max_eq_right h]
  linarith

theorem tent_sq_row {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (k : ℕ) :
    x^2 + 2*(∑ d ∈ range k, (tent x (d+1))^2) ≤ 2*x/3 + x^3/2 := by
  let f (d : ℕ) := x*(max 0 (1-d*x-x/2))^3
  have h : 3*(∑ d ∈ range k, (tent x (d+1))^2) ≤ f 0 - f k := by
    rw [mul_sum,← sum_range_sub' f]
    refine sum_le_sum fun d _ => ?_
    have hs := mul_le_mul_of_nonneg_left (midpoint_sq hx (1-(d+1:ℕ)*x)) hx.le
    rw [show 1-((↑(d+1:ℕ):ℝ)*x)+x/2 = 1-d*x-x/2 by push_cast; ring] at hs
    unfold f tent
    linarith
  have he : f 0 = x*(1-x/2)^3 := by
    simp only [f,Nat.cast_zero,zero_mul,sub_zero,max_eq_right (by linarith : 0 ≤ 1-x/2)]
  rw [he] at h
  linarith [show 0 ≤ f k by unfold f; positivity, show 0 ≤ x^4 by positivity]

theorem tent_row {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (k : ℕ) :
    x + 2*(∑ d ∈ range k, tent x (d+1)) ≤ 3 := by
  let f (d : ℕ) := (max 0 (1-d*x-x/2))^2
  have h : 2*(∑ d ∈ range k, tent x (d+1)) ≤ f 0 - f k := by
    rw [mul_sum,← sum_range_sub' f]
    refine sum_le_sum fun d _ => ?_
    have hs := midpoint hx (1-(d+1:ℕ)*x)
    rw [show 1-((↑(d+1:ℕ):ℝ)*x)+x/2 = 1-d*x-x/2 by push_cast; ring] at hs
    unfold f tent
    linarith
  have he : f 0 = (1-x/2)^2 := by
    simp only [f,Nat.cast_zero,zero_mul,sub_zero,max_eq_right (by linarith : 0 ≤ 1-x/2)]
  rw [he] at h
  nlinarith [show 0 ≤ f k by unfold f; positivity]

end OracleCount.PseudoRegular
