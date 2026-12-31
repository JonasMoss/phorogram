import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The likelihood deviance of a Poisson count has a bounded exponential moment. The bound is the
same for every mean, however small. -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor

/-- Half of the Poisson deviance of the count k against the mean μ. -/
def dev (μ : ℝ) (k : ℕ) : ℝ := k*log (k/μ) - k + μ

theorem dev_nonneg {μ : ℝ} (hμ : 0 < μ) (k : ℕ) : 0 ≤ dev μ k := by
  unfold dev
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hμ.le
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := one_sub_inv_le_log_of_pos (div_pos hk' hμ)
  have h2 := mul_le_mul_of_nonneg_left h hk'.le
  have h3 : (k:ℝ)*(1-(k/μ)⁻¹) = k-μ := by field_simp
  linarith

theorem set_le {P Q : Measure ℕ} [IsProbabilityMeasure Q] {s : Set ℕ} {c : ℝ≥0∞}
    (h : ∀ j ∈ s, P {j} ≤ c*Q {j}) : P s ≤ c := by
  rw [← Measure.tsum_indicator_apply_singleton P s .of_discrete]
  calc _ ≤ ∑' j, c*s.indicator (fun j => Q {j}) j := by
        refine tsum_le_tsum fun j => ?_
        by_cases hj : j ∈ s
        · simpa [hj] using h j hj
        · simp [hj]
    _ = c*Q s := by
        rw [ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton Q s .of_discrete]
    _ ≤ c*1 := by gcongr; exact prob_le_one
    _ = c := mul_one c

theorem singleton (r : ℝ≥0) (j : ℕ) :
    poissonMeasure r {j} = ENNReal.ofReal (exp (-r)*r^j/j.factorial) := by
  rw [← poissonMeasure_real_singleton, ofReal_measureReal]

/-- Chernoff's bound, by comparison with the Poisson law of mean k. -/
theorem tail {μ : ℝ≥0} (hμ : 0 < μ) {k : ℕ} {s : Set ℕ}
    (h : ∀ j ∈ s, ((μ:ℝ)/k)^j ≤ (μ/k)^k) (hk : 0 < k) :
    (poissonMeasure μ).real s ≤ exp (-dev μ k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hμ' : (0:ℝ) < μ := by exact_mod_cast hμ
  refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ?_
  refine set_le (Q := poissonMeasure (k:ℝ≥0)) fun j hj => ?_
  rw [singleton, singleton, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : exp (-dev μ k) = exp (k-μ)*((μ:ℝ)/k)^k := by
    have h2 : ((μ:ℝ)/k)^k = exp (k*log (μ/k)) := by
      rw [mul_comm, exp_mul, exp_log (by positivity), rpow_natCast]
    rw [h2, ← exp_add, dev, log_div hk'.ne' hμ'.ne', log_div hμ'.ne' hk'.ne']
    congr 1; ring
  have h3 : exp (-(μ:ℝ)) = exp (k-μ)*exp (-k) := by rw [← exp_add]; congr 1; ring
  have h4 : (μ:ℝ)^j = (μ/k)^j*k^j := by rw [← mul_pow, div_mul_cancel₀ _ hk'.ne']
  rw [h1, h3, h4, NNReal.coe_natCast]
  calc _ = exp (k-μ)*(μ/k)^j*(exp (-k)*k^j/j.factorial) := by ring
    _ ≤ exp (k-μ)*(μ/k)^k*(exp (-k)*k^j/j.factorial) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j hj) (exp_pos _).le) (by positivity)
    _ = _ := by ring

theorem root_step {x y φ : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hφ : 0 ≤ φ) (h : φ^2*x ≤ 1) :
    φ*(x-y) ≤ 2*(√x-√y) := by
  have hx := hy.trans hyx
  have h1 := sqrt_le_sqrt hyx
  have h2 : φ*√x ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, sq_sqrt hx]; simpa using h
  have h3 : φ*√y ≤ 1 := (mul_le_mul_of_nonneg_left h1 hφ).trans h2
  calc φ*(x-y) = (φ*√x+φ*√y)*(√x-√y) := by
        nth_rw 1 [← sq_sqrt hx, ← sq_sqrt hy]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem moment {μ : ℝ≥0} (hμ : 0 < μ) :
    ∑' k, ENNReal.ofReal (exp (dev μ k/2))*poissonMeasure μ {k} ≤ 4 := by
  have hμ' : (0:ℝ) < μ := by exact_mod_cast hμ
  set P := poissonMeasure μ
  set a : ℕ → ℝ := fun k => √(P.real (Ici k))
  set b : ℕ → ℝ := fun k => √(P.real (Iio k))
  have ha (k) : P.real (Ici k) = P.real {k} + P.real (Ici (k+1)) := by
    rw [← measureReal_union (by simp) .of_discrete]
    congr 1; ext j; simp; omega
  have hb (k) : P.real (Iio (k+1)) = P.real {k} + P.real (Iio k) := by
    rw [← measureReal_union (by simp) .of_discrete]
    congr 1; ext j; simp
  have hsq (k) : exp (dev μ k/2)^2 = exp (dev μ k) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hcomb {s : Set ℕ} {k : ℕ} (h : P.real s ≤ exp (-dev μ k)) :
      exp (dev μ k/2)^2*P.real s ≤ 1 := by
    rw [hsq]
    calc _ ≤ exp (dev μ k)*exp (-dev μ k) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  have hstep (k : ℕ) : exp (dev μ k/2)*P.real {k} ≤ 2*(a k-a (k+1)) + 2*(b (k+1)-b k) := by
    have a1 : a (k+1) ≤ a k := sqrt_le_sqrt (by rw [ha k]; linarith [measureReal_nonneg (μ := P) (s := {k})])
    have b1 : b k ≤ b (k+1) := sqrt_le_sqrt (by rw [hb k]; linarith [measureReal_nonneg (μ := P) (s := {k})])
    rcases le_or_gt (μ:ℝ) k with h | h
    · have hk : 0 < k := by exact_mod_cast hμ'.trans_le h
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have h1 := tail (s := Ici k) hμ (fun j hj => pow_le_pow_of_le_one (by positivity)
        ((div_le_one hk').2 h) hj) hk
      have h2 := root_step (y := P.real (Ici (k+1))) measureReal_nonneg
        (by rw [ha k]; linarith [measureReal_nonneg (μ := P) (s := {k})]) (exp_pos (dev μ k/2)).le (hcomb h1)
      rw [ha k, add_sub_cancel_right, ← ha k] at h2
      linarith
    · have h1 : P.real (Iio (k+1)) ≤ exp (-dev μ k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have : (Iio (0+1) : Set ℕ) = {0} := by ext j; simp
          rw [this, poissonMeasure_real_singleton]; simp [dev]
        · have hk' : (0:ℝ) < k := by exact_mod_cast hk
          exact tail hμ (fun j hj => pow_le_pow_right₀ ((one_le_div hk').2 h.le)
            (Nat.lt_succ_iff.1 hj)) hk
      have h2 := root_step (y := P.real (Iio k)) measureReal_nonneg
        (by rw [hb k]; linarith [measureReal_nonneg (μ := P) (s := {k})]) (exp_pos (dev μ k/2)).le (hcomb h1)
      rw [hb k, add_sub_cancel_right, ← hb k] at h2
      linarith
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  have h1 (k) : ENNReal.ofReal (exp (dev μ k/2))*P {k} = ENNReal.ofReal (exp (dev μ k/2)*P.real {k}) := by
    rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_measureReal]
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine (Finset.sum_le_sum fun k _ => hstep k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_range_sub]
  have h2 : a 0 ≤ 1 := sqrt_le_one.2 measureReal_le_one
  have h3 : b K ≤ 1 := sqrt_le_one.2 measureReal_le_one
  have h4 : 0 ≤ a K := sqrt_nonneg _
  have h5 : 0 ≤ b 0 := sqrt_nonneg _
  norm_num
  linarith

/-- **The deviance has a bounded exponential moment**, also when the true mean r is at most the
reference mean μ and at least μ - 1. -/
theorem deviance_moment {r : ℝ≥0} {μ : ℝ} (hμ : 0 < μ) (h1 : (r:ℝ) ≤ μ) (h2 : μ ≤ r+1) :
    ∫⁻ k, ENNReal.ofReal (exp (dev μ k/2)) ∂poissonMeasure r ≤ 11 := by
  lift μ to ℝ≥0 using hμ.le
  have h3 (k : ℕ) : poissonMeasure r {k} ≤ ENNReal.ofReal (exp 1)*poissonMeasure μ {k} := by
    rw [singleton, singleton, ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : exp (-(r:ℝ)) ≤ exp 1*exp (-μ) := by rw [← exp_add, exp_le_exp]; linarith
    calc _ ≤ exp 1*exp (-μ)*(μ:ℝ)^k/k.factorial := by gcongr
      _ = _ := by ring
  rw [lintegral_countable']
  calc _ ≤ ∑' k, ENNReal.ofReal (exp 1)*(ENNReal.ofReal (exp (dev μ k/2))*poissonMeasure μ {k}) := by
        refine tsum_le_tsum fun k => ?_
        rw [mul_left_comm]
        gcongr
        exact h3 k
    _ ≤ ENNReal.ofReal (exp 1)*4 := by
        rw [ENNReal.tsum_mul_left]; gcongr; exact moment (by exact_mod_cast hμ)
    _ ≤ ENNReal.ofReal (11/4)*ENNReal.ofReal 4 := by
        rw [ENNReal.ofReal_ofNat]; gcongr; linarith [exp_one_lt_d9]
    _ = 11 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

end OracleCount.NoFloor
