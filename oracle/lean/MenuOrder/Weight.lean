import MenuOrder.Rate

/-! # Removing a tilt from a Poisson walk

A Poisson walk with a small drift ±B per unit of time is compared with a walk without drift. If the
walk ends at a height at most M, the density is bounded below (`weight_right`, `weight_left`). -/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.MenuOrder

/-- The density of the Poisson law of mean b with respect to the one of mean a. -/
def weight (a b : ℝ≥0) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a-b) * (b/a:ℝ)^k)

theorem weight_law {a : ℝ≥0} (b : ℝ≥0) (ha : 0 < a) :
    poissonMeasure b = (poissonMeasure a).withDensity (weight a b) := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [withDensity_apply _ (.of_discrete), lintegral_singleton, weight, poissonMeasure_singleton,
    poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, div_pow]
  field_simp

theorem weight_prod {a : ℝ≥0} (b : ℝ≥0) {m : ℕ} (k : Fin m → ℕ) :
    ∏ i, weight a b (k i) =
      ENNReal.ofReal (Real.exp (m*(a-b)) * (b/a:ℝ)^(∑ i, k i)) := by
  simp only [weight]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, ← Real.exp_natCast_mul]
  simp

/-- The total count is at most the mean plus TM, and the new rate is smaller. -/
theorem weight_right {a b : ℝ≥0} {m : ℕ} {T B ω M : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B) (hBT : 2*B ≤ T)
    (hM : 0 ≤ M) (hω : 0 < ω) (ha : (m:ℝ)*a = T^2*ω) (hb : (b:ℝ) = (1-B/T)*a) (k : Fin m → ℕ)
    (hk : ((∑ i, k i : ℕ):ℝ) ≤ T^2*ω + T*M) :
    1 ≤ ENNReal.ofReal (Real.exp (2*M*B + 2*B^2*ω)) * ∏ i, weight a b (k i) := by
  have hT0 : 0 < T := by linarith
  have ha0 : (0:ℝ) < a := by
    have : 0 < (m:ℝ)*a := by rw [ha]; positivity
    exact pos_of_mul_pos_right this (Nat.cast_nonneg m)
  rw [weight_prod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : B/T ≤ 1/2 := by rw [div_le_iff₀ hT0]; linarith
  have hx0 : 0 ≤ B/T := by positivity
  have e : (b:ℝ)/a = 1 - B/T := by rw [hb]; field_simp
  have h2 : 0 < 1 - B/T := by linarith
  have hl : -(B/T) - 2*(B/T)^2 ≤ Real.log (1-B/T) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h2)
    have : (1-B/T)⁻¹ ≤ 1 + B/T + 2*(B/T)^2 := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith [mul_nonneg (sq_nonneg (B/T)) (sub_nonneg.2 hx)]
    linarith
  have hl0 : Real.log (1-B/T) ≤ 0 := Real.log_nonpos h2.le (by linarith)
  rw [e, ← Real.exp_log h2, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  rw [Real.exp_log h2]
  have h3 : (m:ℝ)*(a-b) = B*T*ω := by
    rw [hb, show (m:ℝ)*(a-(1-B/T)*a) = m*a*(B/T) by ring, ha]; field_simp
  have h4 := mul_le_mul_of_nonpos_right hk hl0
  have h5 := mul_le_mul_of_nonneg_left hl (show 0 ≤ T^2*ω + T*M by positivity)
  have h6 : (T^2*ω + T*M) * (-(B/T) - 2*(B/T)^2) = -(B*T*ω) - 2*B^2*ω - M*B - M*B*(2*B/T) := by
    field_simp; ring
  have h7 : M*B*(2*B/T) ≤ M*B*1 := mul_le_mul_of_nonneg_left (by linarith [mul_div_assoc 2 B T])
    (by positivity)
  rw [h3]; linarith

/-- The total count is at least the mean minus TM, and the new rate is larger. -/
theorem weight_left {a b : ℝ≥0} {m : ℕ} {T B ω M : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B) (hBT : 2*B ≤ T)
    (hM : 0 ≤ M) (hω : 0 < ω) (ha : (m:ℝ)*a = T^2*ω) (hb : (b:ℝ) = (1+B/T)*a) (k : Fin m → ℕ)
    (hk : T^2*ω - T*M ≤ ((∑ i, k i : ℕ):ℝ)) :
    1 ≤ ENNReal.ofReal (Real.exp (2*M*B + 2*B^2*ω)) * ∏ i, weight a b (k i) := by
  have hT0 : 0 < T := by linarith
  have ha0 : (0:ℝ) < a := by
    have : 0 < (m:ℝ)*a := by rw [ha]; positivity
    exact pos_of_mul_pos_right this (Nat.cast_nonneg m)
  rw [weight_prod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : B/T ≤ 1/2 := by rw [div_le_iff₀ hT0]; linarith
  have hx0 : 0 ≤ B/T := by positivity
  have e : (b:ℝ)/a = 1 + B/T := by rw [hb]; field_simp
  have h2 : 0 < 1 + B/T := by linarith
  have hl : B/T - (B/T)^2 ≤ Real.log (1+B/T) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h2)
    have : (1+B/T)⁻¹ ≤ 1 - B/T + (B/T)^2 := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith [mul_nonneg (sq_nonneg (B/T)) hx0]
    linarith
  have hl1 : 0 ≤ B/T - (B/T)^2 := by nlinarith
  rw [e, ← Real.exp_log h2, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  rw [Real.exp_log h2]
  have h3 : (m:ℝ)*(a-b) = -(B*T*ω) := by
    rw [hb, show (m:ℝ)*(a-(1+B/T)*a) = -(m*a*(B/T)) by ring, ha]; field_simp
  have h4 : (T^2*ω - T*M) * (B/T - (B/T)^2) ≤ ((∑ i, k i : ℕ):ℝ) * Real.log (1+B/T) :=
    (mul_le_mul_of_nonneg_right hk hl1).trans
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have h6 : (T^2*ω - T*M) * (B/T - (B/T)^2) = B*T*ω - B^2*ω - M*B + M*B*(B/T) := by
    field_simp; ring
  have h7 : 0 ≤ M*B*(B/T) := by positivity
  have h8 : 0 ≤ M*B := by positivity
  have h9 : 0 ≤ B^2*ω := by positivity
  rw [h3]; linarith

end OracleCount.MenuOrder
