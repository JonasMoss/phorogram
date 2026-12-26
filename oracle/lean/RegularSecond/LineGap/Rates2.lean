module

public import RegularSecond.LineGap.Rates

/-! # The other numbers -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {X x n l m : ℝ}

theorem Big.x0 (h : Big X x n l m) : 0 < x := by linarith [h.x1]
theorem Big.n0 (h : Big X x n l m) : 0 < n := by rw [h.pow]; exact pow_pos h.x0 _
theorem Big.m0 (h : Big X x n l m) : 0 < m := by linarith [h.m1, h.x0]
theorem Big.l0 (h : Big X x n l m) : 0 < l := by linarith [h.log1]
theorem Big.X0 (h : Big X x n l m) : 0 < X := by linarith [h.one]
theorem Big.lx (h : Big X x n l m) : l ≤ x := by
  have := h.log
  have := le_mul_of_one_le_left h.l0.le h.one
  linarith

theorem Big.Kl (h : Big X x n l m) {K : ℝ} (hK : K ≤ X) : K * l ≤ x :=
  (mul_le_mul_of_nonneg_right hK h.l0.le).trans h.log

/-- The width of the increments. -/
theorem Big.lam (h : Big X x n l m) {F N : ℝ} (hF : 0 ≤ F) (hN : 0 ≤ N) (hNn : N ≤ n)
    (h1 : 20 ≤ X) (h2 : 2 * F ≤ X) : √N * (20 * l * √(F * (2 / m))) ≤ x ^ 35 ∧
      √N * (20 * l * (F * (2 / m))) ≤ x ^ 19 := by
  have hx := h.x0
  have hm := h.m0
  have hn := h.n0
  have hl := h.Kl h1
  have hF' : F * (2 / m) ≤ 2 * F / x ^ 33 := by
    rw [mul_div_assoc', mul_comm F 2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h.low
  constructor
  · have e : √N * (20 * l * √(F * (2 / m))) = 20 * l * √(N * (F * (2 / m))) := by
      rw [sqrt_mul hN]; ring
    have h3 : √(N * (F * (2 / m))) ≤ x ^ 34 := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ n * (2 * F / x ^ 33) := by gcongr
        _ = 2 * F * x ^ 67 := by rw [h.pow]; field_simp
        _ ≤ x ^ 68 := h.pw h2 (by norm_num)
        _ = _ := by ring
    rw [e]
    calc _ ≤ x * x ^ 34 := by have := h.l0; gcongr
      _ = _ := by ring
  · have h3 : √N ≤ x ^ 50 := by
      refine sqrt_le_iff.2 ⟨by positivity, hNn.trans (le_of_eq ?_)⟩
      rw [h.pow]; ring
    have := h.l0
    calc _ ≤ x ^ 50 * (x * (2 * F / x ^ 33)) := by gcongr
      _ = 2 * F * x ^ 18 := by field_simp
      _ ≤ _ := h.pw h2 (by norm_num)

/-- The mesh of the origin and the width is much finer than the distances of the observations. -/
theorem Big.fine (h : Big X x n l m) {F w W R : ℝ} (hF : 0 ≤ F) (hw : 0 ≤ w) (hW : W ≤ w * m)
    (hR : R = n ^ 5) (h1 : 2 * F * (w + 2) ≤ X) (h2 : w + 2 ≤ X) : (W + 2) / R ≤ 1 ∧
      n ^ 2 * (2 * F * ((W + 2) / R)) ≤ 1 / x ∧ n * (F * ((W + 2) / R)) ≤ 1 := by
  have hx := h.x0
  have hx1 := h.x1
  have hW2 : W + 2 ≤ (w + 2) * x ^ 34 := by
    have := one_le_pow₀ (n := 34) hx1
    have : w * m ≤ w * x ^ 34 := by gcongr; exact h.high
    linarith
  have hR' : R = x ^ 500 := by rw [hR, h.pow]; ring
  have h3 : n ^ 2 * (2 * F * ((W + 2) / R)) ≤ 1 / x := by
    calc _ ≤ n ^ 2 * (2 * F * ((w + 2) * x ^ 34 / R)) := by rw [hR']; gcongr
      _ = 2 * F * (w + 2) * x ^ 234 / x ^ 500 := by rw [hR', h.pow]; ring
      _ ≤ x ^ 235 / x ^ 500 := by gcongr; exact h.pw h1 (by norm_num)
      _ = 1 / x * (1 / x ^ 264) := by field_simp
      _ ≤ 1 / x * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact one_le_pow₀ hx1
      _ = _ := mul_one _
  refine ⟨?_, h3, ?_⟩
  · rw [hR', div_le_one (by positivity)]
    exact hW2.trans ((h.pw h2 (b := 35) (by norm_num)).trans (pow_le_pow_right₀ hx1 (by norm_num)))
  · have hn1 : 1 ≤ n := by rw [h.pow]; exact one_le_pow₀ hx1
    by_cases hW0 : 0 ≤ W + 2
    · have hR0 : 0 < R := by rw [hR']; positivity
      have h0 : 0 ≤ F * ((W + 2) / R) := by positivity
      have : 1 / x ≤ 1 := by rw [div_le_one hx]; exact hx1
      nlinarith [mul_le_mul_of_nonneg_right hn1 (mul_nonneg h.n0.le h0)]
    · have hR0 : 0 < R := by rw [hR']; positivity
      have h0 : F * ((W + 2) / R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hF
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le)
      nlinarith [h.n0]

/-- The number of mesh points, and the chance that one of them is not tame. -/
theorem Big.mesh (h : Big X x n l m) (hl : l = Real.log n) {w W R U : ℝ} (hw : 0 ≤ w) (hW0 : 0 ≤ W)
    (hW : W ≤ w * m) (hR : R = n ^ 5) (hU0 : 0 ≤ U) (hU : U ≤ 2 * m * R + 1) (h1 : 8 ≤ X)
    (h2 : 24 * (2 * w + 1) ≤ X) :
    2 * ((U + 1) * R) ≤ n ^ 12 ∧ Real.log (n ^ 12) = 12 * l ∧
      (U + 1) * R * ((2 * W + 1) * (2 * exp (1 - 20 * l))) ≤ 1 / x ∧ 7 / n ^ 12 ≤ 7 / x := by
  have hx := h.x0
  have hx1 := h.x1
  have hn := h.n0
  have hR' : R = x ^ 500 := by rw [hR, h.pow]; ring
  have hR1 : 1 ≤ R := by rw [hR']; exact one_le_pow₀ hx1
  have hm1 : 1 ≤ m := hx1.trans h.m1
  have hUR : 2 * ((U + 1) * R) ≤ n ^ 12 := by
    have : 1 ≤ m * R := one_le_mul_of_one_le_of_one_le hm1 hR1
    calc _ ≤ 2 * ((2 * m * R + 1 + 1) * R) := by gcongr
      _ ≤ 2 * ((4 * (m * R)) * R) := by
          have : 2 * m * R + 1 + 1 ≤ 4 * (m * R) := by linarith
          gcongr
      _ = 8 * m * R ^ 2 := by ring
      _ ≤ 8 * x ^ 34 * R ^ 2 := by gcongr; exact h.high
      _ = 8 * x ^ 1034 := by rw [hR']; ring
      _ ≤ x ^ 1200 := h.pw h1 (by norm_num)
      _ = _ := by rw [h.pow]; ring
  refine ⟨hUR, by rw [log_pow, hl]; norm_num, ?_, ?_⟩
  · have he : exp (1 - 20 * l) ≤ 3 / n ^ 20 := by
      have e1 : exp (20 * l) = n ^ 20 := by
        rw [hl, show (20:ℝ) * Real.log n = ((20:ℕ):ℝ) * Real.log n by norm_num, exp_natCast_mul, exp_log hn]
      rw [exp_sub, e1]
      gcongr
      linarith [exp_one_lt_d9]
    have hWx : 2 * W + 1 ≤ (2 * w + 1) * x ^ 34 := by
      have := one_le_pow₀ (n := 34) hx1
      have : w * m ≤ w * x ^ 34 := by gcongr; exact h.high
      linarith
    calc _ ≤ n ^ 12 * (((2 * w + 1) * x ^ 34) * (2 * (3 / n ^ 20))) := by
          gcongr
          have : 0 ≤ (U + 1) * R := by positivity
          linarith
      _ = 6 * (2 * w + 1) * x ^ 34 / x ^ 800 := by rw [h.pow]; field_simp; ring
      _ ≤ x ^ 35 / x ^ 800 := by gcongr; exact h.pw (by linarith) (by norm_num)
      _ = 1 / x * (1 / x ^ 764) := by field_simp
      _ ≤ 1 / x * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact one_le_pow₀ hx1
      _ = _ := mul_one _
  · gcongr
    rw [h.pow, ← pow_mul]; exact le_self_pow₀ hx1 (by norm_num)

/-- A mesh of x³² points at the end of the resampling interval. The
exponential count bound makes a tolerance of x³⁵ enough even on this mesh. -/
theorem Big.ends (h : Big X x n l m) {F r : ℝ} (hF : 0 < F) (hr0 : 4 * F * x ^ 32 ≤ r)
    (hr1 : r ≤ 4 * F * x ^ 32 + 1) (h1 : 32 * F * (4 * F + 2) ≤ X)
    (h2 : 32 ≤ X) (hl : l = Real.log n) :
    n * (F * (2 / m / r)) ≤ x ^ 35 / 2 ∧ 2 * (1 / x ^ 34) ≤ 1 ∧
      2 * ((r + 1) * (2 * exp (n * (1 / x ^ 34) ^ 2 * (F * (2 / m)) -
        1 / x ^ 34 * (x ^ 35 / 2)))) ≤ 1 / x := by
  have hx := h.x0
  have hx1 := h.x1
  have hn := h.n0
  have hm := h.m0
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have h3 : 4 * F + 2 ≤ X := by nlinarith
  have h4 : 2 * F ≤ x := by linarith [h.large]
  refine ⟨?_,?_,?_⟩
  · calc _ ≤ n * (F * (2 / x ^ 33 / (4 * F * x ^ 32))) := by gcongr; exact h.low
      _ = _ := by rw [h.pow]; field_simp; ring
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [h.large,le_self_pow₀ hx1 (by norm_num : (34:ℕ) ≠ 0)]
  · have h5 : r + 1 ≤ x ^ 33 := by
      refine le_trans ?_ (h.pw h3 (a := 32) (by norm_num))
      linarith [one_le_pow₀ (n := 32) hx1]
    have e1 : n * (1 / x ^ 34) ^ 2 * (F * (2 / m)) ≤ 1 := by
      calc _ ≤ n * (1 / x ^ 34) ^ 2 * (F * (2 / x ^ 33)) := by gcongr; exact h.low
        _ = 2 * F / x := by rw [h.pow]; field_simp
        _ ≤ 1 := (div_le_one hx).mpr h4
    have e2 : exp (n * (1 / x ^ 34) ^ 2 * (F * (2 / m)) - 1 / x ^ 34 * (x ^ 35 / 2)) ≤ 1 / n := by
      rw [show 1/n = exp (-l) by rw [hl,exp_neg, exp_log hn,one_div],exp_le_exp]
      rw [show 1 / x ^ 34 * (x ^ 35 / 2) = x/2 by field_simp]
      linarith [h.Kl h2,h.log1]
    calc _ ≤ 2 * (x ^ 33 * (2 * (1 / n))) := by gcongr
      _ = 4 * x ^ 33 / n := by ring
      _ ≤ x ^ 99 / n := by gcongr; exact h.pw (by linarith) (by norm_num)
      _ = _ := by rw [h.pow]; field_simp

/-- The number of observations inside, and the chance. -/
theorem Big.inside (h : Big X x n l m) {p N : ℝ} (hp : 0 < p) (h1 : 2 / p ≤ X)
    (hN : |N - n * p| ≤ x ^ 51) : n * p / 2 ≤ N ∧ n / (x ^ 51) ^ 2 ≤ 1 / x := by
  have hx := h.x0
  have hx1 := h.x1
  constructor
  · have h2 : 2 / p * x ^ 51 ≤ x ^ 100 := h.pw h1 (by norm_num)
    have h3 : x ^ 51 ≤ n * p / 2 := by
      rw [h.pow]
      calc x ^ 51 = 2 / p * x ^ 51 * (p / 2) := by field_simp
        _ ≤ x ^ 100 * (p / 2) := by gcongr
        _ = _ := by ring
    linarith [(abs_le.1 hN).1]
  · rw [h.pow]
    calc _ = 1 / x * (1 / x ^ 1) := by field_simp
      _ ≤ 1 / x * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact one_le_pow₀ hx1
      _ = _ := mul_one _

end OracleCount.RegularSecond.LineGap
