module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The arithmetic of the best number of bins. All quantities are divided by H²L with H = (6Λ)^(1/3):
b is the bias, u and v are Λ times the numbers of long and of short bins. The bias of equal bins of width H
is 1/12, and their number is 1/6. -/
@[expose] public section
namespace OracleCount.BestCount

variable {b u v e t y κ : ℝ}

/-- Few bins more than the real cuts: the bias stays near 1/12. -/
theorem lower_num (hy : 0 ≤ y) (hy1 : y < 1) (he : 0 ≤ e) (he1 : e ≤ 1/100) (hb : 0 ≤ b) (hv : v ≤ 1/2)
    (h1 : (1-e)*b+(1-2*e)*u ≤ 1/4+8*e+2*e*v) (h2 : y^2/4*(1-6*e*v)-y^3*u ≤ b)
    (hκ : κ*(1-y^3) ≤ (y^2-y^3)/4-11*e) : κ ≤ b := by
  have a1 : b+u ≤ 1/4+10*e := by
    have : (1-2*e)*(b+u) ≤ (1-2*e)*(1/4+10*e) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have y3 : 0 ≤ y^3 := by positivity
  have y2 : y^2 ≤ 1 := by nlinarith
  have y4 : y^3 < 1 := by nlinarith
  have a2 : y^3*(b+u) ≤ y^3*(1/4+10*e) := mul_le_mul_of_nonneg_left a1 y3
  have a3 : y^2*(e*v) ≤ 1*(e*(1/2)) := by
    rcases le_or_gt 0 v with h|h
    · gcongr
    · nlinarith [mul_nonneg (sq_nonneg y) he]
  have a4 : y^3*e ≤ 1*e := by gcongr
  have : κ*(1-y^3) ≤ b*(1-y^3) := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

theorem lower_choice {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/12) :
    (1/12-ε)*(1-(1-ε)^3) ≤ ((1-ε)^2-(1-ε)^3)/4-11*(ε^2/100) := by
  nlinarith [mul_pos h0 h0,mul_pos (mul_pos h0 h0) h0,mul_nonneg (mul_pos h0 h0).le (sub_nonneg.mpr h1),
    mul_nonneg (mul_pos (mul_pos h0 h0) h0).le (sub_nonneg.mpr h1)]

/-- The price (1+t)³Λ: few short bins, and bias near 1/12. -/
theorem upper_num (ht : 0 < t) (ht1 : t ≤ 1/20) (he : 0 ≤ e) (he1 : e ≤ t^4) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : (1-e)*b+((1+t)^3-e)*u+((1+t)^3-1-e)*v ≤ 1/12+(1+t)^3/6+9*e)
    (h2 : ∀ x, 0 ≤ x → x^2/4*(1-6*e*v)-x^3*u ≤ b) : b+((1+e)*v+e*u+e) ≤ 1/12+2*t := by
  have t3 : 0 < t^3 := by positivity
  have e3 : e ≤ t^3/20 := by nlinarith
  have t2 : t^2 ≤ t/20 := by nlinarith
  have t3' : t^3 ≤ t^2/20 := by nlinarith [sq_nonneg t]
  have e4 : e ≤ 1/1000 := by nlinarith
  have y1 : (1+t)^3 = 1+3*t+3*t^2+t^3 := by ring
  have p1 : 0 ≤ (1-e)*b := mul_nonneg (by linarith) hb
  have p2 : 0 ≤ ((1+t)^3-e)*u := mul_nonneg (by rw [y1]; nlinarith) hu
  have p3 : 2*t*v ≤ ((1+t)^3-1-e)*v := mul_le_mul_of_nonneg_right (by rw [y1]; nlinarith) hv
  have b1 : b ≤ 1/2 := by nlinarith
  have u1 : u ≤ 1/2 := by nlinarith [mul_nonneg (show 0 ≤ (1+t)^3-e-99/100 by rw [y1]; nlinarith) hu]
  have v1 : t*v ≤ 1/6 := by nlinarith
  have ev : e*v ≤ t^3/6 := by
    calc e*v ≤ t^4*v := by gcongr
      _ = t^3*(t*v) := by ring
      _ ≤ t^3*(1/6) := by gcongr
      _ = _ := by ring
  have s1 : b+(1+t)^3*u+((1+t)^3-1)*v ≤ 1/12+(1+t)^3/6+t^3 := by nlinarith [mul_le_mul_of_nonneg_left b1 he,mul_le_mul_of_nonneg_left u1 he]
  have q1 := h2 (1+t) (by linarith)
  have q2 := h2 (1+2*t) (by linarith)
  have ev0 : 0 ≤ e*v := mul_nonneg he hv
  have w1 : (1+t)^2/4*(6*(e*v)) ≤ t^3 := by
    have : (1+t)^2/4*6 ≤ 2 := by nlinarith
    nlinarith
  have w2 : (1+2*t)^2/4*(6*(e*v)) ≤ t^3 := by
    have : (1+2*t)^2/4*6 ≤ 2 := by nlinarith
    nlinarith
  have s2 : ((1+t)^3-1)*v ≤ t^2 := by linarith
  have s3 : v ≤ t/3 := by
    have : 3*t*v ≤ ((1+t)^3-1)*v := mul_le_mul_of_nonneg_right (by rw [y1]; nlinarith) hv
    have : 3*t*v ≤ 3*t*(t/3) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have v0 : 0 ≤ ((1+t)^3-1)*v := mul_nonneg (by rw [y1]; nlinarith) hv
  have s4 : 1/6-t/2 ≤ u := by
    have g : (3*t+9*t^2+7*t^3)*u ≥ t/2+t^2/2-3*t^3 := by linarith
    have t4 : 0 < t^3*t := by positivity
    have g2 : (3*t+9*t^2+7*t^3)*(1/6-t/2) ≤ t/2+t^2/2-3*t^3 := by linarith
    exact le_of_mul_le_mul_left (g2.trans g) (by positivity)
  have s5 : (1+t)^3*(1/6-t/2) ≤ (1+t)^3*u := by gcongr
  have s6 : (1+t)^3*t ≤ 13/10*t := by
    have : (1+t)^3 ≤ 13/10 := by rw [y1]; nlinarith
    gcongr
  have s7 : b ≤ 1/12+13/20*t+t^3 := by linarith
  have s8 : e*u ≤ e*(1/2) := by gcongr
  have s9 : e*v ≤ t^3/6 := ev
  linarith
end OracleCount.BestCount
