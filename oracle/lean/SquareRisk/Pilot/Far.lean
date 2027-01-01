module

public import SquareRisk.Pilot.Point

/-! # A step far from its mean

`far_bound`: if the true step is not clear and the number of observations is normal, then a step is
used only if it is far from its mean, and its error is at most four exponential terms. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
variable {K a κ N n x₁ x₂ ξ₁ ξ₂ : ℝ}

theorem far_sq {z : ℝ} (hκ : 0 < κ) (hN : 0 < N) (hz : √(κ * N) / 8 ≤ z) :
    z ^ 2 ≤ far κ N z := by
  have hl : 0 < lam κ N := by unfold lam; positivity
  have hl2 : lam κ N ^ 2 = κ / N / 62500 := by
    rw [lam, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have h1 := Real.pow_div_factorial_le_exp (lam κ N * z) (by positivity) 2
  rw [div_le_iff₀ (by positivity), mul_pow, hl2] at h1
  norm_num [Nat.factorial] at h1
  have h2 : κ / 2000 ≤ lam κ N * z := by
    have e : lam κ N * (√(κ * N) / 8) = κ / 2000 := by
      have : √(κ / N) * √(κ * N) = κ := by
        rw [← Real.sqrt_mul (by positivity), show κ / N * (κ * N) = κ ^ 2 by field_simp,
          Real.sqrt_sq hκ.le]
      rw [lam]; linear_combination this / 2000
    rw [← e]; exact mul_le_mul_of_nonneg_left hz hl.le
  have h3 : Real.exp (lam κ N * z) ≤ Real.exp (-(κ/2000)) * Real.exp (2 * lam κ N * z) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : z ^ 2 = 62500 * N / κ * (κ / N / 62500 * z ^ 2) := by field_simp
  rw [h4, far]
  calc _ ≤ 62500 * N / κ * (Real.exp (lam κ N * z) * 2) := by gcongr
    _ ≤ 62500 * N / κ * (Real.exp (-(κ/2000)) * Real.exp (2 * lam κ N * z) * 2) := by gcongr
    _ = _ := by ring

theorem far_abs {z : ℝ} (hκ : 0 < κ) (hN : 0 < N) (hz : √(κ * N) / 8 ≤ |z|) :
    z ^ 2 ≤ far κ N z + far κ N (-z) := by
  have h1 := far_sq hκ hN hz
  rw [sq_abs] at h1
  have := far_nonneg hκ hN z
  have := far_nonneg hκ hN (-z)
  rcases abs_choice z with h | h <;> rw [h] at h1 <;> linarith

theorem far_bound (hK : 0 < K) (ha : 0 ≤ a) (hN : 0 < N) (hn : 0 < n) (hn1 : N ≤ 4 * n)
    (hn2 : n ≤ 4 * N) (h1 : |x₁| ≤ 2 * n) (h2 : |x₂| ≤ 2 * n)
    (hA : pr K a n ≤ x₁ ^ 2 + x₂ ^ 2) (hκ : κ = K * (1 + Real.log (1 + a * N)))
    (hu : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ κ * N / 100) :
    κ ≤ 80 * N ∧ (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 ≤
      2 * (far κ N (x₁ - ξ₁) + far κ N (-(x₁ - ξ₁)) + (far κ N (x₂ - ξ₂) + far κ N (-(x₂ - ξ₂)))) := by
  have hl := log_nonneg' ha hn.le
  have hl' := log_nonneg' ha hN.le
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have h3 := used hK ha hn h1 h2 hA
  have h4 : 1 + Real.log (1 + a * N) ≤ 12/5 * (1 + Real.log (1 + a * n)) := by
    have e1 : 1 + a * N ≤ 4 * (1 + a * n) := by nlinarith [mul_le_mul_of_nonneg_left hn1 ha]
    have e2 := Real.log_le_log (by positivity) e1
    have e3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_mul (by norm_num) (by positivity), e3] at e2
    linarith [Real.log_two_lt_d9]
  have h5 : κ ≤ 12/5 * (K * (1 + Real.log (1 + a * n))) := by
    rw [hκ]; nlinarith [mul_le_mul_of_nonneg_left h4 hK.le]
  refine ⟨by linarith, ?_⟩
  have h6 : κ * N / (48/5) ≤ x₁ ^ 2 + x₂ ^ 2 := by
    refine le_trans ?_ hA
    rw [pr]
    have := mul_le_mul h5 hn1 hN.le (by positivity)
    linarith
  have hy : (√(κ * N)) ^ 2 = κ * N := Real.sq_sqrt (by positivity)
  set y := √(κ * N)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have f1 := far_nonneg hκ0 hN
  by_cases c : |x₁ - ξ₁| ≤ |x₂ - ξ₂|
  · have c2 := sq_le_sq.mpr c
    have : y / 8 ≤ |x₂ - ξ₂| := by
      by_contra h
      have h := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h).le 2
      rw [sq_abs] at h
      have k : ∀ x ξ : ℝ, x ^ 2 ≤ 5/2 * (x - ξ) ^ 2 + 5/3 * ξ ^ 2 := fun x ξ => by
        nlinarith [sq_nonneg (3 * x - 5 * ξ)]
      have := k x₁ ξ₁
      have := k x₂ ξ₂
      nlinarith [mul_pos hκ0 hN]
    linarith [far_abs hκ0 hN this, f1 (x₁ - ξ₁), f1 (-(x₁ - ξ₁))]
  · have c2 := sq_le_sq.mpr (not_le.mp c).le
    have : y / 8 ≤ |x₁ - ξ₁| := by
      by_contra h
      have h := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h).le 2
      rw [sq_abs] at h
      have k : ∀ x ξ : ℝ, x ^ 2 ≤ 5/2 * (x - ξ) ^ 2 + 5/3 * ξ ^ 2 := fun x ξ => by
        nlinarith [sq_nonneg (3 * x - 5 * ξ)]
      have := k x₁ ξ₁
      have := k x₂ ξ₂
      nlinarith [mul_pos hκ0 hN]
    linarith [far_abs hκ0 hN this, f1 (x₂ - ξ₂), f1 (-(x₂ - ξ₂))]

end OracleCount.SquareRisk.Pilot
