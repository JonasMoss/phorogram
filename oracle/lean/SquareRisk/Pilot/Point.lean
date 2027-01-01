module

public import SquareRisk.Pilot.Moments

/-! # One interval, for a given sample

n is the number of observations, N its mean, (x₁,x₂) are the scaled coefficients of the step and
(ξ₁,ξ₂) their means. The step is used if x₁² + x₂² is at least the price `pr K a n`.

* `err_clear`: a bound for the error that serves if the true step is clear.
* `err_unclear`: if it is not clear, a step is used only if there are far too many observations
  (`few`), far too few (`many`), or the step is far from its mean (`far`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
variable {K a κ N n x₁ x₂ ξ₁ ξ₂ : ℝ}

/-- The price of a step, in units of 1/(m²w). -/
def pr (K a n : ℝ) : ℝ := K * (1 + Real.log (1 + a * n)) * n

/-- The squared error of the step that is used or not, in units of 1/(m²w). -/
def err (K a n x₁ x₂ ξ₁ ξ₂ : ℝ) : ℝ :=
  if pr K a n ≤ x₁ ^ 2 + x₂ ^ 2 then (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 else ξ₁ ^ 2 + ξ₂ ^ 2

theorem err_nonneg : 0 ≤ err K a n x₁ x₂ ξ₁ ξ₂ := by unfold err; split_ifs <;> positivity

theorem log_nonneg' (ha : 0 ≤ a) (hn : 0 ≤ n) : 0 ≤ Real.log (1 + a * n) :=
  Real.log_nonneg (by nlinarith [mul_nonneg ha hn])

theorem log_split (ha : 0 ≤ a) (hN : 0 < N) (hn : 0 ≤ n) :
    Real.log (1 + a * n) ≤ Real.log (1 + a * N) + n / N := by
  have h1 : 1 + a * n ≤ (1 + a * N) * Real.exp (n / N) := by
    have h2 := Real.add_one_le_exp (n / N)
    have h3 : a * n = a * N * (n / N) := by field_simp
    have h4 : 0 ≤ a * N := by positivity
    have h5 : 0 ≤ n / N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  have h6 := Real.log_le_log (by positivity) h1
  rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h6

theorem err_clear (hK : 0 ≤ K) (ha : 0 ≤ a) (hN : 0 < N) (hn : 0 ≤ n) :
    err K a n x₁ x₂ ξ₁ ξ₂ ≤ 3 * ((x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2) +
      2 * (K * (1 + Real.log (1 + a * N)) * n + K / N * n ^ 2) := by
  have h1 : pr K a n ≤ K * (1 + Real.log (1 + a * N)) * n + K / N * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left (log_split ha hN hn) (mul_nonneg hK hn)
    have e : K / N * n ^ 2 = K * n * (n / N) := by ring
    rw [pr, e]; linarith
  have h0 : 0 ≤ pr K a n := by have := log_nonneg' ha hn; unfold pr; positivity
  unfold err
  split_ifs with h
  · nlinarith [sq_nonneg (x₁ - ξ₁), sq_nonneg (x₂ - ξ₂)]
  · nlinarith [sq_nonneg (2 * x₁ - ξ₁), sq_nonneg (2 * x₂ - ξ₂), sq_nonneg (x₁ - ξ₁),
      sq_nonneg (x₂ - ξ₂)]

/-- (1+aN)^(-3) -/
def dec (a N : ℝ) : ℝ := (1 + a * N) ^ (-3:ℤ)

theorem dec_pos (ha : 0 ≤ a) (hN : 0 ≤ N) : 0 < dec a N := by unfold dec; positivity

theorem le_dec (ha : 0 ≤ a) (hN : 0 ≤ N) {x y : ℝ} (h : x * (1 + a * N) ^ 3 ≤ y) :
    x ≤ y * dec a N := by
  have h1 : 0 < 1 + a * N := by positivity
  rw [dec, zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem dec_le_one (ha : 0 ≤ a) (hN : 0 ≤ N) : dec a N ≤ 1 := by
  have h1 : 1 ≤ 1 + a * N := by nlinarith [mul_nonneg ha hN]
  rw [dec, zpow_neg]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_pow₀ h1)

theorem cube_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ 6 * Real.exp t := by
  have := Real.pow_div_factorial_le_exp t ht 3
  rw [div_le_iff₀ (by positivity)] at this
  norm_num [Nat.factorial] at this; linarith

/-- The term for far too many observations. -/
def few (K a N n : ℝ) : ℝ := 38400 / K * dec a N *
  (if N ≤ 1 then N ^ 3 * Real.exp ((1 - Real.log N) * n) else Real.exp (1 * n) * Real.exp (-(2 * N)))

/-- The term for far too few observations. -/
def many (K a N n : ℝ) : ℝ := 25/2 * N ^ 5 * dec a N * Real.exp (26/100 * N) * Real.exp ((-1) * n)

/-- The number λ. -/
def lam (κ N : ℝ) : ℝ := √(κ / N) / 250

/-- One of the four terms for a step far from its mean. -/
def far (κ N z : ℝ) : ℝ := 125000 * N / κ * Real.exp (-(κ / 2000)) * Real.exp (2 * lam κ N * z)

theorem far_nonneg (hκ : 0 < κ) (hN : 0 < N) (z : ℝ) : 0 ≤ far κ N z := by unfold far; positivity

/-- A used step has many observations. -/
theorem used (hK : 0 < K) (ha : 0 ≤ a) (hn : 0 < n) (h1 : |x₁| ≤ 2 * n) (h2 : |x₂| ≤ 2 * n)
    (hA : pr K a n ≤ x₁ ^ 2 + x₂ ^ 2) : K * (1 + Real.log (1 + a * n)) ≤ 8 * n := by
  have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at e1 e2
  unfold pr at hA
  refine le_of_mul_le_mul_right ?_ hn
  nlinarith

theorem rel_exp (hK : 0 < K) (ha : 0 ≤ a) (hn : 0 < n)
    (h : K * (1 + Real.log (1 + a * n)) ≤ 8 * n) : 1 + a * n ≤ Real.exp (8 * n / K) := by
  have h0 : 0 < 1 + a * n := by positivity
  rw [← Real.log_le_iff_le_exp h0, le_div_iff₀ hK]
  nlinarith

theorem diff_le (h1 : |x₁| ≤ 2 * n) (k1 : |ξ₁| ≤ 2 * N) : (x₁ - ξ₁) ^ 2 ≤ 4 * (n + N) ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x₁ ξ₁).trans (add_le_add h1 k1)) 2
  rw [sq_abs] at h; linarith

theorem few_bound (hK : 1000 ≤ K) (ha : 0 ≤ a) (hN : 0 < N) (hn : 0 < n) (hnN : 4 * N ≤ n)
    (h1 : |x₁| ≤ 2 * n) (h2 : |x₂| ≤ 2 * n) (k1 : |ξ₁| ≤ 2 * N) (k2 : |ξ₂| ≤ 2 * N)
    (hA : pr K a n ≤ x₁ ^ 2 + x₂ ^ 2) : (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 ≤ few K a N n := by
  have hK0 : 0 < K := by linarith
  have h3 := used hK0 ha hn h1 h2 hA
  have h4 := rel_exp hK0 ha hn h3
  have h5 : K ≤ 8 * n := by nlinarith [log_nonneg' ha hn.le]
  have h6 : (1 + a * N) ^ 3 ≤ Real.exp (n / 4) := by
    have e1 : 1 + a * N ≤ Real.exp (8 * n / K) := by
      refine le_trans ?_ h4; nlinarith [mul_le_mul_of_nonneg_left (by linarith : N ≤ n) ha]
    refine (pow_le_pow_left₀ (by positivity) e1 3).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [div_eq_mul_inv, mul_comm 8 n]
    have : K⁻¹ ≤ 1/1000 := by rw [inv_le_comm₀ hK0 (by norm_num)]; norm_num; exact hK
    push_cast; nlinarith
  have h7 := cube_exp (by positivity : 0 ≤ n / 4)
  have h8 : (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 ≤ 25/2 * n ^ 2 := by
    have := diff_le h1 k1
    have := diff_le h2 k2
    nlinarith
  have h9 : ((x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2) * (1 + a * N) ^ 3 ≤
      38400 / K * Real.exp (n / 2) := by
    have e : Real.exp (n / 2) = Real.exp (n / 4) * Real.exp (n / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ 25/2 * n ^ 2 * Real.exp (n / 4) := by gcongr
      _ ≤ _ := by
        rw [div_mul_eq_mul_div 38400, le_div_iff₀ hK0, e]
        have : n ^ 3 ≤ 384 * Real.exp (n / 4) := by nlinarith
        calc _ = 25/2 * n ^ 2 * K * Real.exp (n/4) := by ring
          _ ≤ 25/2 * n ^ 2 * (8 * n) * Real.exp (n/4) := by gcongr
          _ = 100 * n ^ 3 * Real.exp (n/4) := by ring
          _ ≤ 100 * (384 * Real.exp (n/4)) * Real.exp (n/4) := by gcongr
          _ = _ := by ring
  refine (le_dec ha hN.le h9).trans ?_
  rw [few, mul_right_comm]
  have := dec_pos ha hN.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with hN1
  · have e : N ^ 3 = Real.exp (3 * Real.log N) := by
      rw [← Real.exp_log hN, ← Real.exp_natCast_mul, Real.log_exp]; norm_num
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.log_nonpos hN.le hN1]
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

theorem many_bound (hK : 1000 ≤ K) (ha : 0 ≤ a) (hN : 0 < N) (hn : 0 < n) (hnN : 4 * n ≤ N)
    (h1 : |x₁| ≤ 2 * n) (h2 : |x₂| ≤ 2 * n) (k1 : |ξ₁| ≤ 2 * N) (k2 : |ξ₂| ≤ 2 * N)
    (hA : pr K a n ≤ x₁ ^ 2 + x₂ ^ 2) :
    K ≤ 2 * N ∧ (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 ≤ many K a N n := by
  have hK0 : 0 < K := by linarith
  have h3 := used hK0 ha hn h1 h2 hA
  have h4 := rel_exp hK0 ha hn h3
  have h5 : K ≤ 8 * n := by nlinarith [log_nonneg' ha hn.le]
  refine ⟨by linarith, ?_⟩
  have h6 : (1 + a * N) ^ 3 ≤ N ^ 3 * Real.exp (n / 25) := by
    have e1 : 1 + a * N ≤ N * Real.exp (8 * n / K) := by
      have : 0 ≤ a * n := by positivity
      have : a * N * 1 ≤ a * N * n := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hN.le]
    refine (pow_le_pow_left₀ (by positivity) e1 3).trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_eq_mul_inv, mul_comm 8 n]
    have : K⁻¹ ≤ 1/1000 := by rw [inv_le_comm₀ hK0 (by norm_num)]; norm_num; exact hK
    push_cast; nlinarith
  have h8 : (x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2 ≤ 25/2 * N ^ 2 := by
    have := diff_le h1 k1
    have := diff_le h2 k2
    nlinarith
  have h9 : ((x₁ - ξ₁) ^ 2 + (x₂ - ξ₂) ^ 2) * (1 + a * N) ^ 3 ≤
      25/2 * N ^ 5 * (Real.exp (26/100 * N) * Real.exp ((-1) * n)) := by
    calc _ ≤ 25/2 * N ^ 2 * (N ^ 3 * Real.exp (n / 25)) := by gcongr
      _ = 25/2 * N ^ 5 * Real.exp (n / 25) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add]; gcongr; linarith
  refine (le_dec ha hN.le h9).trans (le_of_eq ?_)
  rw [many]; ring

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
