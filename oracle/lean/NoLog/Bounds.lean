import NoLog.Price

/-! # From the risk of a step to the input of the tree lemma

In units of |I| n^(-2/3) let b be the squared coefficient, R the noise and v the risk. The constant roughness level is g, and
c stands for g^(2/3). -/

open Real
noncomputable section
namespace NoLog

/-- The logarithm of the price is paid by a power. -/
lemma log_pay {q : ℝ} (hq : 2/3 < q) : ∃ L : ℝ, 1 ≤ L ∧ ∀ g : ℝ, 1 ≤ g → g^(2/3:ℝ) * (1 + log g) ≤ L * g^q := by
  have hd : 0 < q - 2/3 := by linarith
  refine ⟨1 + 1/(q-2/3), by linarith [one_div_pos.2 hd], fun g hg => ?_⟩
  have g0 : 0 < g := by linarith
  have h1 := log_le_rpow_div g0.le hd
  have h2 := one_le_rpow hg hd.le
  calc g^(2/3:ℝ) * (1 + log g) ≤ g^(2/3:ℝ) * (g^(q-2/3) + g^(q-2/3)/(q-2/3)) := by gcongr
    _ = (1 + 1/(q-2/3)) * (g^(2/3:ℝ) * g^(q-2/3)) := by ring
    _ = _ := by rw [← rpow_add g0]; congr 2; ring

variable {R y b v G g q L ε : ℝ}

theorem bounds (hL2 : g^(2/3:ℝ) * (1 + log g) ≤ L * g^q) (hg : 1 ≤ g) (G0 : 0 ≤ G) (hG : G ≤ 2*g) (hR : 0 ≤ R)
    (hy : 0 ≤ y) (hb : 0 ≤ b) (b1 : b * R^2 ≤ G^2) (b2 : b ≤ y * R) (v1 : v ≤ 1536 * ((1 + log⁺ R) * R))
    (v2 : v ≤ 4096 * (b + R * min 1 y * ε)) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (e2 : R^3 * ε ≤ 1) :
    (R / g^(2/3:ℝ) ≤ 1 → v ≤ 20480 * L * g^q * (R / g^(2/3:ℝ))) ∧
    (1 ≤ R / g^(2/3:ℝ) → v ≤ 20480 * L * g^q * (1 / (R / g^(2/3:ℝ))^2)) ∧
    v ≤ 20480 * L * g^q * y^(2/3:ℝ) := by
  have g0 : 0 < g := by linarith
  have l0 : 0 ≤ log g := log_nonneg hg
  set c := g^(2/3:ℝ) with hc
  have c1 : 1 ≤ c := one_le_rpow hg (by norm_num)
  have c0 : 0 < c := by linarith
  have c3 : c^3 = g^2 := by rw [hc, ← rpow_natCast, ← rpow_mul g0.le, ← rpow_natCast]; norm_num
  have cL : c ≤ L * g^q := by nlinarith
  have hbg : b * R^2 ≤ 4 * g^2 := by nlinarith
  have hm0 : 0 ≤ min 1 y := le_min zero_le_one hy
  have hY : 0 ≤ y^(2/3:ℝ) := by positivity
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have hRc : R ≤ c := (div_le_one c0).1 h
    have h1 : log⁺ R ≤ log g := by
      have hcg : c ≤ g := by
        calc c ≤ g^(1:ℝ) := rpow_le_rpow_of_exponent_le hg (by norm_num)
          _ = g := rpow_one g
      rw [← posLog_eq_log (by rw [abs_of_nonneg g0.le]; exact hg)]
      exact posLog_le_posLog (by linarith) (hRc.trans hcg)
    have h2 : 0 ≤ R/c := by positivity
    calc v ≤ 1536 * ((1 + log g) * R) := v1.trans (by gcongr)
      _ = 1536 * (c * (1 + log g)) * (R/c) := by field_simp
      _ ≤ 20480 * (L * g^q) * (R/c) := by gcongr; norm_num
      _ = _ := by ring
  · have hR0 : 0 < R := by have := (one_le_div c0).1 h; linarith
    have h1 : v * R^2 ≤ 20480 * g^2 := by
      have a1 : R * min 1 y * ε * R^2 ≤ 1 := by
        calc R * min 1 y * ε * R^2 = min 1 y * (R^3 * ε) := by ring
          _ ≤ 1 * 1 := by gcongr; exact min_le_left _ _
          _ = 1 := one_mul 1
      have := mul_le_mul_of_nonneg_right v2 (sq_nonneg R)
      nlinarith
    have h2 : v ≤ 20480 * g^2/R^2 := by rw [le_div_iff₀ (by positivity)]; exact h1
    calc v ≤ 20480 * c * (1/(R/c)^2) := h2.trans_eq (by rw [← c3]; field_simp)
      _ ≤ 20480 * (L * g^q) * (1/(R/c)^2) := by gcongr
      _ = _ := by ring
  · have h1 : b ≤ 2 * c * y^(2/3:ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have e : (y^(2/3:ℝ))^3 = y^2 := by rw [← rpow_natCast, ← rpow_mul hy, ← rpow_natCast]; norm_num
      calc b^3 = b * b^2 := by ring
        _ ≤ b * (y*R)^2 := by gcongr
        _ = b * R^2 * y^2 := by ring
        _ ≤ 4 * g^2 * y^2 := by gcongr
        _ ≤ 8 * c^3 * y^2 := by rw [c3]; nlinarith [mul_nonneg (sq_nonneg g) (sq_nonneg y)]
        _ = _ := by rw [mul_pow, mul_pow, e]; ring
    have h2 : R * ε ≤ 1 := by
      rcases le_total R 1 with h | h
      · nlinarith
      · have : R ≤ R^3 := by nlinarith [mul_nonneg hR (by nlinarith : 0 ≤ R^2 - 1)]
        exact (mul_le_mul_of_nonneg_right this e0).trans e2
    have h3 : min 1 y ≤ y^(2/3:ℝ) := by
      rcases le_total y 1 with h | h
      · rw [min_eq_right h]
        rcases hy.eq_or_lt with h0 | h0
        · rw [← h0]; positivity
        · calc y = y^(1:ℝ) := (rpow_one y).symm
            _ ≤ _ := rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
      · rw [min_eq_left h]; exact one_le_rpow h (by norm_num)
    have h4 : R * min 1 y * ε ≤ c * y^(2/3:ℝ) := by
      calc R * min 1 y * ε = R * ε * min 1 y := by ring
        _ ≤ 1 * y^(2/3:ℝ) := by gcongr
        _ ≤ c * y^(2/3:ℝ) := by gcongr
    have h5 : c * y^(2/3:ℝ) ≤ L * g^q * y^(2/3:ℝ) := by gcongr
    linarith [mul_nonneg c0.le hY]

/-- What is below the last level. Here l is the length of the interval. -/
theorem below {p W a l G : ℝ} (hp : 2/3 < p) (ha : 1 ≤ a) (hl : 0 < l) (hla : l * a^6 ≤ 1) (G0 : 0 ≤ G) (hW : l * G^p ≤ W) :
    l * G ≤ (1 + W) / a^2 * (1 + G^p) := by
  have a0 : 0 < a := by linarith
  have hGp : 0 ≤ G^p := rpow_nonneg G0 _
  have W0 : 0 ≤ W := (mul_nonneg hl.le hGp).trans hW
  have a6 : 1 ≤ a^6 := one_le_pow₀ ha
  have hl1 : l ≤ 1 := by nlinarith
  have h1 : l * a^2 ≤ 1 := by
    have : a^2 ≤ a^6 := pow_le_pow_right₀ ha (by norm_num)
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have easy : G ≤ 1 + G^p → l * G * a^2 ≤ (1 + W) * (1 + G^p) := fun h => by
    calc l * G * a^2 = l * a^2 * G := by ring
      _ ≤ 1 * (1 + G^p) := by gcongr
      _ ≤ _ := by gcongr; linarith
  rcases le_total G 1 with hG | hG
  · exact easy (by linarith)
  rcases le_total 1 p with hp1 | hp1
  · refine easy ?_
    have := rpow_le_rpow_of_exponent_le hG hp1
    rw [rpow_one] at this; linarith
  have p0 : 0 < p := by linarith
  have Gp : 0 < G := by linarith
  have h2 : G^p ≤ W/l := by rw [le_div_iff₀ hl]; linarith
  have hk : (1-p)/p ≤ 1/2 := by rw [div_le_iff₀ p0]; linarith
  have hk0 : 0 ≤ (1-p)/p := div_nonneg (by linarith) p0.le
  have h3 : 1 ≤ (1+W)/l := by rw [le_div_iff₀ hl]; linarith
  have h4 : G^(1-p) ≤ √((1+W)/l) := by
    calc G^(1-p) = (G^p)^((1-p)/p) := by rw [← rpow_mul G0]; congr 1; field_simp
      _ ≤ ((1+W)/l)^((1-p)/p) := by gcongr; exact h2.trans (by gcongr; linarith)
      _ ≤ ((1+W)/l)^(1/2:ℝ) := rpow_le_rpow_of_exponent_le h3 hk
      _ = _ := (sqrt_eq_rpow _).symm
  have h5 : l * a^2 * √((1+W)/l) ≤ 1 + W := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, sq_sqrt (by positivity)]
    have : a^4 ≤ a^6 := pow_le_pow_right₀ ha (by norm_num)
    have : l * a^4 ≤ 1 := by nlinarith
    calc (l*a^2)^2 * ((1+W)/l) = l * a^4 * (1+W) := by field_simp
      _ ≤ 1 * (1+W) := by gcongr
      _ ≤ (1+W)^2 := by nlinarith
  calc l * G * a^2 = l * a^2 * G^(1-p) * G^p := by
        rw [mul_assoc (l*a^2), ← rpow_add Gp, sub_add_cancel, rpow_one]; ring
    _ ≤ l * a^2 * √((1+W)/l) * G^p := by gcongr
    _ ≤ (1+W) * (1 + G^p) := by gcongr; linarith

end NoLog
