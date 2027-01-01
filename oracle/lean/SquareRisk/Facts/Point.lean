module

public import SquareRisk.Interface

/-! # Lemma 5 for one interval, and the sums over the levels

Here w is the length of an interval around x, a the mean of f on it, b = f x, M³ the size of half of
the sample, u = a/(M w), and the roughness of f² at x is A³. Each term is at most a constant times
min(t, 1/t) for a number t that grows by a fixed factor from level to level. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts

/-- The smaller one of t and 1/t. -/
def two (t : ℝ) : ℝ := min t t⁻¹

theorem two_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ two t := le_min h (inv_nonneg.mpr h)

/-- One step of the telescoping sum. -/
theorem two_step {q t : ℝ} (hq : 1 < q) (ht : 0 ≤ t) :
    two t ≤ 2*(1+q)/(q-1) * (q*t/(1+q*t)) - 2*(1+q)/(q-1) * (t/(1+t)) := by
  have h1 := sub_pos.mpr hq
  have h2 : 0 < 1+q*t := by positivity
  have h3 : 0 < 1+t := by positivity
  have e : 2*(1+q)/(q-1) * (q*t/(1+q*t)) - 2*(1+q)/(q-1) * (t/(1+t)) =
      2*(1+q)*t/((1+q*t)*(1+t)) := by field_simp; ring
  rw [e]
  rcases le_total t 1 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have : (1+q*t)*(1+t) ≤ (1+q)*2 := by gcongr <;> nlinarith
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have h0 : 0 < t := by linarith
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ h0]
    have : (1+q*t)*(1+t) ≤ ((1+q)*t)*(2*t) := by gcongr <;> nlinarith
    nlinarith

/-- **The sum over the levels is bounded.** -/
theorem two_sum {q c : ℝ} (hq : 1 < q) (hc : 0 ≤ c) :
    ∑' j : ℕ, ENNReal.ofReal (two (c*q^j)) ≤ ENNReal.ofReal (2*(1+q)/(q-1)) := by
  have h1 := sub_pos.mpr hq
  have hp (j : ℕ) : 0 ≤ c*q^j := by positivity
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => two_nonneg (hp j)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => two_step hq (hp j)
  have e (j : ℕ) : q*(c*q^j) = c*q^(j+1) := by ring
  simp only [e] at h2
  rw [Finset.sum_range_sub (fun j => 2*(1+q)/(q-1) * (c*q^j/(1+c*q^j)))] at h2
  refine h2.trans ?_
  have h3 : c*q^n/(1+c*q^n) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith [hp n])
  have h4 : 0 ≤ c*q^0/(1+c*q^0) := div_nonneg (hp 0) (by linarith [hp 0])
  have h5 : 0 ≤ 2*(1+q)/(q-1) := by positivity
  nlinarith

variable {A K M w a b e s : ℝ}

/-- If the mean a is not within a factor 2 of b, it is small. -/
theorem irregular {B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a^2 - b^2| ≤ 5*B)
    (hr : ¬ (b/2 ≤ a ∧ a ≤ 2*b)) : a^2 ≤ 9*B := by
  have h1 := abs_le.mp h
  rcases not_and_or.mp hr with h2 | h2
  · have : (2*a)^2 ≤ b^2 := by gcongr; linarith
    nlinarith
  · have : (2*b)^2 ≤ a^2 := by gcongr; linarith
    nlinarith

/-- **A term of the sum S.** -/
theorem step_point (hA : 0 < A) (hK : 1 ≤ K) (hM : 0 < M) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (h1 : e ≤ A^3*w^2) (h2 : a^2*e ≤ A^6*w^3) (h3 : |a^2 - b^2| ≤ 5*(A^3*w))
    (hs : 0 < s) (hs1 : s^2*(M^2*A*w) = 1) :
    M^2/w * min e (K*(1 + Real.log (1 + a/(M*w)))*a/M^3) ≤
      4*K*(1 + Real.log (1 + 3*A^2))*A^2 * (two (b/(M*w*A^2)) + two s) := by
  set u := a/(M*w)
  set L := 1 + Real.log (1 + 3*A^2)
  have hu : 0 ≤ u := by positivity
  have hL : 1 ≤ L := by
    have := Real.log_nonneg (by nlinarith [sq_nonneg A] : 1 ≤ 1 + 3*A^2); linarith
  set t := b/(M*w*A^2)
  have ht : 0 ≤ t := by positivity
  have hC : 4*A^2 ≤ 4*K*L*A^2 := by
    have : 1 ≤ K*L := one_le_mul_of_one_le_of_one_le hK hL
    nlinarith [sq_nonneg A]
  have hlog : u ≤ 3*A^2 → 1 + Real.log (1+u) ≤ L := fun h => by
    have := Real.log_le_log (by linarith : 0 < 1+u) (by linarith : 1+u ≤ 1 + 3*A^2)
    simp only [L]; linarith
  have e2 : M^2/w * (K*(1 + Real.log (1 + u))*a/M^3) = K*(1 + Real.log (1+u))*u := by
    simp only [u]; field_simp
  have b1 : M^2/w * min e (K*(1 + Real.log (1 + u))*a/M^3) ≤ M^2/w*e := by
    gcongr; exact min_le_left _ _
  have b2 : M^2/w * min e (K*(1 + Real.log (1 + u))*a/M^3) ≤ K*(1 + Real.log (1+u))*u := by
    rw [← e2]; gcongr; exact min_le_right _ _
  have t0 := two_nonneg ht
  have s0 := two_nonneg hs.le
  by_cases hr : b/2 ≤ a ∧ a ≤ 2*b
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s0) (by positivity))
    have et : t*A^2 = b/(M*w) := by simp only [t]; field_simp
    have u1 : u ≤ 2*(t*A^2) := by
      rw [et, ← mul_div_assoc]; simp only [u]; gcongr; exact hr.2
    have u2 : t*A^2/2 ≤ u := by
      rw [et, div_right_comm]; simp only [u]; gcongr; exact hr.1
    rcases le_total t 1 with h | h
    · have e3 : two t = t := min_eq_left (by
        rcases ht.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact h.trans ((one_le_inv₀ h0).mpr h))
      rw [e3]
      have h5 : u ≤ 2*A^2 := by nlinarith [sq_nonneg A]
      calc _ ≤ K*(1 + Real.log (1+u))*u := b2
        _ ≤ K*L*(2*(t*A^2)) := by
          gcongr; exact hlog (by nlinarith [sq_nonneg A])
        _ ≤ _ := by
          have : 0 ≤ K*L*A^2*t := by positivity
          nlinarith
    · have h0 : 0 < t := by linarith
      have e3 : two t = t⁻¹ := min_eq_right ((inv_le_one₀ h0).mpr h |>.trans h)
      rw [e3]
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) u2
      have h5 : M^2/w*e*u^2 ≤ A^6 := by
        have : M^2/w*e*u^2 = a^2*e/w^3 := by simp only [u]; field_simp
        rw [this, div_le_iff₀ (by positivity)]; exact h2
      have h6 : (t*A^2/2)^2 ≤ u^2 := by gcongr
      have h7 : 0 ≤ M^2/w*e := by positivity
      have h8 : M^2/w*e*t ≤ 4*A^2 := by
        have h9 := mul_le_mul_of_nonneg_left h6 h7
        have h10 : (M^2/w*e*t^2)*A^4 ≤ (4*A^2)*A^4 := by nlinarith
        have h11 := le_of_mul_le_mul_right h10 (by positivity)
        refine le_trans ?_ h11
        gcongr; nlinarith
      calc _ ≤ M^2/w*e := b1
        _ ≤ 4*A^2*t⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h0]; exact h8
        _ ≤ _ := by gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left t0) (by positivity))
    have h4 := irregular ha hb h3 hr
    have u1 : u ≤ 3*A^2*s := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have : (3*A^2*s)^2 = 9*(A^3*w)/(M*w)^2 := by
        rw [eq_div_iff (by positivity)]
        calc _ = 9*(A^3*w)*(s^2*(M^2*A*w)) := by ring
          _ = _ := by rw [hs1, mul_one]
      rw [this]; simp only [u]; rw [div_pow]; gcongr
    rcases le_total s 1 with h | h
    · have e3 : two s = s := min_eq_left (h.trans ((one_le_inv₀ hs).mpr h))
      rw [e3]
      calc _ ≤ K*(1 + Real.log (1+u))*u := b2
        _ ≤ K*L*(3*A^2*s) := by
          gcongr; exact hlog (u1.trans (by nlinarith [sq_nonneg A]))
        _ ≤ _ := by
          have : 0 ≤ K*L*A^2*s := by positivity
          nlinarith
    · have e3 : two s = s⁻¹ := min_eq_right ((inv_le_one₀ hs).mpr h |>.trans h)
      rw [e3]
      have h5 : M^2/w*e ≤ A^2*s⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hs]
        calc M^2/w*e*s ≤ M^2/w*(A^3*w^2)*s^2 := by gcongr; nlinarith
          _ = A^2*(s^2*(M^2*A*w)) := by field_simp
          _ = A^2 := by rw [hs1, mul_one]
      refine b1.trans (h5.trans ?_)
      gcongr
      nlinarith [sq_nonneg A]

/-- **A term of the sum F.** -/
theorem false_point (hA : 1 ≤ A) (hM : 0 < M) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h3 : |a^2 - b^2| ≤ 5*(A^3*w)) (hs : 0 < s) (hs1 : s^2*(M^2*w) = 1) :
    a/(M*w) * min ((M^3*(w*a))^2) ((1 + a/(M*w))^(-3:ℤ)) ≤ 2*two (b/(M*w)) + 3*A^2*two s := by
  set u := a/(M*w)
  have hu : 0 ≤ u := by positivity
  set t := b/(M*w)
  have ht : 0 ≤ t := by positivity
  have t0 := two_nonneg ht
  have s0 := two_nonneg hs.le
  have hz : (1+u)^(-3:ℤ) = ((1+u)^3)⁻¹ := by rw [zpow_neg]; norm_cast
  have b1 : u * min ((M^3*(w*a))^2) ((1+u)^(-3:ℤ)) ≤ u * ((1+u)^3)⁻¹ := by
    rw [← hz]; gcongr; exact min_le_right _ _
  have b2 : u * ((1+u)^3)⁻¹ ≤ u :=
    mul_le_of_le_one_right hu (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have b3 : 0 < u → u * ((1+u)^3)⁻¹ ≤ u⁻¹ := fun h => by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h]
    nlinarith [pow_pos h 3]
  by_cases hr : b/2 ≤ a ∧ a ≤ 2*b
  · have h3 : 0 ≤ 3*A^2*two s := by positivity
    refine le_trans ?_ (le_add_of_nonneg_right h3)
    have u1 : u ≤ 2*t := by rw [← mul_div_assoc]; simp only [u]; gcongr; exact hr.2
    have u2 : t/2 ≤ u := by rw [div_right_comm]; simp only [u]; gcongr; exact hr.1
    rcases le_total t 1 with h | h
    · have e3 : two t = t := min_eq_left (by
        rcases ht.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact h.trans ((one_le_inv₀ h0).mpr h))
      rw [e3]; linarith
    · have h0 : 0 < t := by linarith
      have e3 : two t = t⁻¹ := min_eq_right ((inv_le_one₀ h0).mpr h |>.trans h)
      rw [e3]
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) u2
      refine b1.trans ((b3 hu0).trans ?_)
      calc u⁻¹ ≤ (t/2)⁻¹ := by gcongr
        _ = _ := by rw [inv_div, div_eq_mul_inv]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have h4 := irregular ha hb h3 hr
    have hA3 : A^3 ≤ A^4 := pow_le_pow_right₀ hA (by norm_num)
    have u1 : u ≤ 3*A^2*s := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have : (3*A^2*s)^2 = 9*(A^4*w)/(M*w)^2 := by
        rw [eq_div_iff (by positivity)]
        calc _ = 9*(A^4*w)*(s^2*(M^2*w)) := by ring
          _ = _ := by rw [hs1, mul_one]
      rw [this]; simp only [u]; rw [div_pow]; gcongr
      exact h4.trans (by gcongr)
    have hA2 : 1 ≤ A^2 := one_le_pow₀ hA
    rcases le_total s 1 with h | h
    · have e3 : two s = s := min_eq_left (h.trans ((one_le_inv₀ hs).mpr h))
      rw [e3]; linarith
    · have e3 : two s = s⁻¹ := min_eq_right ((inv_le_one₀ hs).mpr h |>.trans h)
      rw [e3]
      have h5 : s⁻¹ ≤ 3*A^2*s⁻¹ := le_mul_of_one_le_left (by positivity) (by linarith)
      refine le_trans ?_ h5
      rcases le_total u s with hus | hus
      · have e4 : M^3*(w*a) * s^4 = u := by
          have : M^3*(w*a) = u*(M^2*w)^2 := by simp only [u]; field_simp
          rw [this]
          calc _ = u*(s^2*(M^2*w))^2 := by ring
            _ = u := by rw [hs1]; ring
        have h6 : (M^3*(w*a))^2 * s^8 = u^2 := by rw [← e4]; ring
        calc _ ≤ u*(M^3*(w*a))^2 := by gcongr; exact min_le_left _ _
          _ ≤ s⁻¹ := by
            rw [← one_div, le_div_iff₀ hs]
            have h7 : u*(M^3*(w*a))^2*s^8 ≤ s^3 := by
              rw [mul_assoc, h6]
              calc u*u^2 = u^3 := by ring
                _ ≤ s^3 := by gcongr
            have h8 : u*(M^3*(w*a))^2*s*s^3 ≤ 1*s^3 := by
              rw [one_mul]
              refine le_trans ?_ h7
              rw [mul_assoc _ s]
              gcongr
              calc s*s^3 = s^4 := by ring
                _ ≤ s^8 := pow_le_pow_right₀ h (by norm_num)
            exact le_of_mul_le_mul_right h8 (by positivity)
      · have hu0 : 0 < u := by linarith
        refine b1.trans ((b3 hu0).trans ?_)
        gcongr

end OracleCount.SquareRisk.Facts
