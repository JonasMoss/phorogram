import NoLog.Price

/-! # What a kept coefficient says

N observations fall into an interval where x are expected, and D is the difference of the two halves. If the coefficient is
kept, D² is at most the sum of three terms. Each has a small mean: many observations, few observations, or a large
difference for the number of observations. -/

open Real
noncomputable section
namespace NoLog

variable {θ N D x s : ℝ}

lemma sq_le_exp {z : ℝ} (hz : 0 ≤ z) : z^2 ≤ 32 * exp (z/4) := by
  have := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ z/4); nlinarith

/-- **The three cases.** -/
theorem kept_le (hθ : 0 < θ) (hx : 0 < x) (hD : |D| ≤ N) (hk : price θ N * N ≤ D^2) (hs : 0 < s)
    (hsx : 64 * s^2 * x = price θ x) :
    D^2 ≤ 64 * exp (-2*x) * exp (-price θ x/64) * (exp N - 1) +
      (if price θ x ≤ x then x^2/4 * exp (x/2) else 0) * exp (-N) +
      32/s^2 * exp (-price θ x/64) * (exp (s*D - s^2*N) + exp (-s*D - s^2*N)) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hD
  have hDN : D^2 ≤ N^2 := sq_le_sq' (by linarith [neg_abs_le D]) ((le_abs_self D).trans hD)
  have t0 := price_ge θ x
  have T1 : 0 ≤ 64 * exp (-2*x) * exp (-price θ x/64) * (exp N - 1) := mul_nonneg (by positivity) (by linarith [one_le_exp hN])
  have T2 : 0 ≤ (if price θ x ≤ x then x^2/4 * exp (x/2) else 0) * exp (-N) := by split_ifs <;> positivity
  have T3 : 0 ≤ 32/s^2 * exp (-price θ x/64) * (exp (s*D - s^2*N) + exp (-s*D - s^2*N)) := by positivity
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0] at hDN; linarith
  have hkN : price θ N ≤ N := by
    have : price θ N * N ≤ N * N := by nlinarith
    exact le_of_mul_le_mul_right this h0
  have b1 := price_ge θ N
  rcases le_total (8*x) N with h1 | h1
  · -- many observations
    have a1 := (price_mono hθ hx.le (by linarith : x ≤ N)).trans hkN
    have a2 : 2 ≤ exp N := by linarith [add_one_le_exp N]
    have a3 : D^2 ≤ 64 * exp (-2*x) * exp (-price θ x/64) * (exp N / 2) := by
      calc D^2 ≤ N^2 := hDN
        _ ≤ 32 * exp (N/4) := sq_le_exp hN
        _ ≤ 32 * exp (-2*x + -price θ x/64 + N) := by gcongr; linarith
        _ = _ := by rw [exp_add, exp_add]; ring
    have a4 : 64 * exp (-2*x) * exp (-price θ x/64) * (exp N / 2) ≤ 64 * exp (-2*x) * exp (-price θ x/64) * (exp N - 1) := by
      gcongr; linarith
    linarith
  rcases le_total N (x/2) with h2 | h2
  · -- few observations
    have a1 := price_ratio (θ := θ) h0 (by linarith : N ≤ x)
    have a2 : price θ x ≤ x := by
      have : N * price θ x ≤ N * x := by nlinarith
      exact le_of_mul_le_mul_left this h0
    rw [ite_eq_left a2] at T2 ⊢
    have a3 : D^2 ≤ x^2/4 * exp (x/2) * exp (-N) := by
      have : 1 ≤ exp (x/2) * exp (-N) := by rw [← exp_add]; exact one_le_exp (by linarith)
      calc D^2 ≤ x^2/4 * 1 := by nlinarith
        _ ≤ x^2/4 * (exp (x/2) * exp (-N)) := by gcongr
        _ = _ := by ring
    linarith
  · -- a large difference
    set d := |D| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hdd : D^2 = d^2 := (sq_abs D).symm
    have a1 : price θ x / 2 ≤ price θ N := by
      rcases le_total N x with h | h
      · have := price_ratio (θ := θ) h0 h
        have : x/2 * price θ x ≤ x * price θ N := (mul_le_mul_of_nonneg_right h2 (by linarith)).trans this
        have : x * (price θ x / 2) ≤ x * price θ N := by linarith
        exact le_of_mul_le_mul_left this hx
      · linarith [price_mono hθ hx.le h]
    have a2 : 32 * s^2 * x * N ≤ d^2 := by
      have := mul_le_mul_of_nonneg_right a1 hN; rw [← hsx] at this; rw [← hdd]; linarith
    have a3 : 2 * s * N ≤ d := by
      refine le_of_sq_le_sq ?_ hd0
      have : s^2 * N * N ≤ s^2 * N * (8*x) := by gcongr
      nlinarith
    have a4 : price θ x / 16 ≤ s * d := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : s^2 * (32 * s^2 * x * N) ≤ s^2 * d^2 := by gcongr
      have : s^2 * (32 * s^2 * x * (x/2)) ≤ s^2 * (32 * s^2 * x * N) := by gcongr
      rw [← hsx]; nlinarith
    have a5 : d^2 ≤ 32/s^2 * exp (s*d/4) := by
      have := sq_le_exp (by positivity : 0 ≤ s*d)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have a6 : exp (s*d - s^2*N) ≤ exp (s*D - s^2*N) + exp (-s*D - s^2*N) := by
      rcases abs_choice D with h | h
      · rw [hd, h]; linarith [exp_pos (-s*D - s^2*N)]
      · rw [hd, h, show s * -D = -s*D by ring]; linarith [exp_pos (s*D - s^2*N)]
    have a7 : d^2 ≤ 32/s^2 * exp (-price θ x/64) * exp (s*d - s^2*N) := by
      refine a5.trans ?_
      rw [mul_assoc, ← exp_add]
      have : s * (2 * s * N) ≤ s * d := by gcongr
      gcongr; linarith
    have a8 := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ 32/s^2 * exp (-price θ x/64))
    linarith

end NoLog
