import Mathlib

/-! # Powers of affinities

`pow_near`: (1-y)^n is close to e^(-D) if n y is close to D and y is small.
`aff_near`: the same for the affinity of two densities with masses m and m' before scaling, where X is the
squared distance of the square roots. -/

open Real
noncomputable section
namespace OracleCount.LocalMinimax

theorem exp_sub_le {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) : |exp s - exp t| ≤ 3 * |s - t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this ht hs (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
  have h1 : exp s ≤ 3 := (exp_le_exp.mpr hs).trans (exp_one_lt_d9.le.trans (by norm_num))
  have h2 := add_one_le_exp (t - s)
  have h3 : exp t = exp s * exp (t - s) := by rw [← exp_add]; congr 1; ring
  rw [h3]
  nlinarith [exp_pos s]

theorem pow_near {n : ℕ} {y D η : ℝ} (hη : η ≤ 1/8) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (h1 : |n * y - D| ≤ η) (h2 : |y| ≤ η) : |(1 - y) ^ n - exp (-D)| ≤ 15 * η := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h1
  have hy : 0 < 1 - y := by linarith
  have e : (1 - y) ^ n = exp (n * log (1 - y)) := by rw [mul_comm, exp_mul, exp_log hy, rpow_natCast]
  have c1 : log (1 - y) ≤ -y := by linarith [log_le_sub_one_of_pos hy]
  have c2 : -y - 2*y^2 ≤ log (1 - y) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hy)
    have : (1 - y)⁻¹ ≤ 1 + y + 2*y^2 := by
      rw [inv_le_iff_one_le_mul₀ hy]
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (by linarith : (0:ℝ) ≤ 1 - 2*y)]
    linarith
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have c3 := mul_le_mul_of_nonneg_left c1 hn
  have c4 := mul_le_mul_of_nonneg_left c2 hn
  have c5 : (n:ℝ) * y^2 ≤ 2*η := by
    have : (n:ℝ)*y^2 = (n*y)*y := by ring
    rw [this]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) h2 (abs_nonneg _) (by norm_num)
  rw [e]
  refine (exp_sub_le (by linarith) (by linarith)).trans ?_
  have : |n * log (1 - y) - -D| ≤ 5*η := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The arithmetic and the geometric mean of two numbers near 1. -/
theorem mean_gap {m m' : ℝ} (h : 1/2 ≤ m) (h' : 1/2 ≤ m') :
    0 ≤ (m + m')/2 - √(m*m') ∧ (m + m')/2 - √(m*m') ≤ (m - m')^2/4 := by
  have hm : 0 ≤ m := by linarith
  have hm' : 0 ≤ m' := by linarith
  rw [sqrt_mul hm]
  have e1 := sq_sqrt hm
  have e2 := sq_sqrt hm'
  have p1 := sqrt_nonneg m
  have p2 := sqrt_nonneg m'
  have e : (m + m')/2 - √m*√m' = (√m - √m')^2/2 := by nlinarith
  rw [e]
  refine ⟨by positivity, ?_⟩
  have e3 : (m - m')^2 = (√m - √m')^2 * (√m + √m')^2 := by
    rw [← mul_pow, ← e1, ← e2]; simp only [sqrt_sq p1, sqrt_sq p2]; ring
  have h5 : 1/2 ≤ √m*√m' := by
    rw [← sqrt_mul hm]; exact le_sqrt_of_sq_le (by nlinarith)
  have h4 : 2 ≤ (√m + √m')^2 := by nlinarith
  rw [e3]; nlinarith [sq_nonneg (√m - √m')]

theorem aff_near {n : ℕ} {m m' X D η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1/100) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hm : |m - 1| ≤ η) (hm' : |m' - 1| ≤ η) (hg : n * (m - m')^2 ≤ η) (hn : 1 ≤ η * n)
    (hX : |n * (X/2) - D| ≤ η) :
    |(((m + m')/2 - X/2)/√(m*m')) ^ n - exp (-D)| ≤ 150 * η := by
  obtain ⟨a1, a2⟩ := abs_le.mp hm
  obtain ⟨b1, b2⟩ := abs_le.mp hm'
  obtain ⟨c1, c2⟩ := abs_le.mp hX
  obtain ⟨g1, g2⟩ := mean_gap (m := m) (m' := m') (by linarith) (by linarith)
  set s := √(m*m') with hs
  have s1 : 1 - η ≤ s := le_sqrt_of_sq_le (by nlinarith)
  have s2 : s ≤ 1 + η := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have s0 : 0 < s := by linarith
  set y := 1 - ((m + m')/2 - X/2)/s with hy
  have ey : y * s = X/2 - ((m+m')/2 - s) := by rw [hy]; field_simp; ring
  have hn0 : (0:ℝ) < n := by
    by_contra h
    have : (n:ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [this] at hn; linarith
  have hE0 : 0 ≤ (n:ℝ) * ((m+m')/2 - s) := by positivity
  have hE : (n:ℝ) * ((m+m')/2 - s) ≤ η := by
    have := mul_le_mul_of_nonneg_left g2 hn0.le
    nlinarith
  have hny : |n*y*s - D| ≤ 2*η := by
    have : n*y*s = n*(X/2) - n*((m+m')/2 - s) := by rw [mul_assoc, ey]; ring
    rw [this]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨d1, d2⟩ := abs_le.mp hny
  have u1 : n*y ≤ 2 := by
    by_contra h
    push Not at h
    nlinarith
  have u2 : -1 ≤ n*y := by
    by_contra h
    push Not at h
    nlinarith
  have k1 : |n*y - D| ≤ 5*η := by
    have : n*y - D = (n*y*s - D) + n*y*(1-s) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : |n*y*(1-s)| ≤ 2*η := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, u1⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by norm_num)
    linarith
  have k2 : |y| ≤ 2*η := by
    have h1 : |n*y| ≤ 2 := abs_le.mpr ⟨by linarith, u1⟩
    rw [abs_mul, abs_of_pos hn0] at h1
    have h2 := mul_le_mul_of_nonneg_right hn (abs_nonneg y)
    nlinarith
  have := pow_near (n := n) (y := y) (D := D) (η := 10*η) (by linarith) hD hD1 (by linarith) (by linarith)
  rw [show ((m + m')/2 - X/2)/s = 1 - y by rw [hy]; ring]
  linarith

end OracleCount.LocalMinimax
