import SampleTree.Words

/-! # One step of the potential

At a dyadic interval let r ≥ 0 and y ≥ 0. Its halves have 2(1±u)r and (1±u)y/2. The function `psi` is bounded by 1, and it
falls from an interval to the mean of its halves by at least min(r, r^(-2), y^(2/3)) / 960, if y r³ ≤ 64 whenever
|u| ≥ 1/4. This replaces the runs of low, calm and rough intervals in section 5 of `oracle/explore/addresses.md`. -/

noncomputable section
namespace NoLog

/-- The potential. -/
def psi (r y : ℝ) : ℝ := min (y^(2/3:ℝ) / 320) (1 / (1 + r))

variable {r y u v : ℝ}

lemma psi_nonneg (hr : 0 ≤ r) (hy : 0 ≤ y) : 0 ≤ psi r y := le_min (by positivity) (by positivity)
lemma psi_le_one (hr : 0 ≤ r) : psi r y ≤ 1 :=
  (min_le_right _ _).trans ((div_le_one (by positivity)).2 (by linarith))

/-- The power 2/3 falls by a factor 2/3 on average. -/
lemma pow_halves (hy : 0 ≤ y) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    ((1+u)*y/2)^(2/3:ℝ) + ((1-u)*y/2)^(2/3:ℝ) ≤ 4/3 * y^(2/3:ℝ) := by
  have b1 : (1+u)^(2/3:ℝ) ≤ 1 + 2/3*u := rpow_one_add_le_one_add_mul_self h1 (by norm_num) (by norm_num)
  have b2 : (1-u)^(2/3:ℝ) ≤ 1 - 2/3*u := by
    have := rpow_one_add_le_one_add_mul_self (s := -u) (by linarith) (p := 2/3) (by norm_num) (by norm_num)
    rw [← sub_eq_add_neg] at this; linarith
  have b3 : (1/2:ℝ)^(2/3:ℝ) ≤ 2/3 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have e : ∀ c : ℝ, 0 ≤ c → (c*y/2)^(2/3:ℝ) = (1/2)^(2/3:ℝ) * (c^(2/3:ℝ) * y^(2/3:ℝ)) := fun c hc => by
    rw [← Real.mul_rpow hc hy, ← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  rw [e _ (by linarith), e _ (by linarith), ← mul_add, ← add_mul]
  have hY : 0 ≤ y^(2/3:ℝ) := by positivity
  calc _ ≤ 2/3 * ((1+u)^(2/3:ℝ) * y^(2/3:ℝ) + (1-u)^(2/3:ℝ) * y^(2/3:ℝ)) := by
        rw [← add_mul]
        have : 0 ≤ (1+u)^(2/3:ℝ) + (1-u)^(2/3:ℝ) := add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
        gcongr
    _ ≤ 2/3 * ((1 + 2/3*u) * y^(2/3:ℝ) + (1 - 2/3*u) * y^(2/3:ℝ)) := by gcongr
    _ = _ := by ring

/-- **One step.** -/
theorem psi_step (hr : 0 ≤ r) (hy : 0 ≤ y) (h1 : -1 ≤ u) (h2 : u ≤ 1) (hu : 1/4 ≤ |u| → y * r^3 ≤ 64)
    (v1 : r ≤ 1 → v ≤ r) (v2 : 1 ≤ r → v ≤ 1/r^2) (v3 : v ≤ y^(2/3:ℝ)) :
    v ≤ 960 * (psi r y - (psi (2*(1+u)*r) ((1+u)*y/2) + psi (2*(1-u)*r) ((1-u)*y/2)) / 2) := by
  have hY : 0 ≤ y^(2/3:ℝ) := by positivity
  rcases le_total (y^(2/3:ℝ) / 320) (1/(1+r)) with h | h
  · have a1 : psi (2*(1+u)*r) ((1+u)*y/2) ≤ ((1+u)*y/2)^(2/3:ℝ) / 320 := min_le_left _ _
    have a2 : psi (2*(1-u)*r) ((1-u)*y/2) ≤ ((1-u)*y/2)^(2/3:ℝ) / 320 := min_le_left _ _
    have a3 := pow_halves hy h1 h2
    rw [psi, min_eq_left h]; linarith
  have a1 : psi (2*(1+u)*r) ((1+u)*y/2) ≤ 1/(1+2*(1+u)*r) := min_le_right _ _
  have a2 : psi (2*(1-u)*r) ((1-u)*y/2) ≤ 1/(1+2*(1-u)*r) := min_le_right _ _
  have n1 : 0 ≤ (1+u)*r := mul_nonneg (by linarith) hr
  have n2 : 0 ≤ (1-u)*r := mul_nonneg (by linarith) hr
  rw [psi, min_eq_right h]
  rcases le_or_gt r (1/4) with hl | hl
  · have a3 : 1/(1+2*(1+u)*r) + 1/(1+2*(1-u)*r) ≤ (2+4*r)/(1+4*r) := by
      rw [div_add_div _ _ (by nlinarith) (by nlinarith), div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith [mul_nonneg n1 n2, mul_nonneg (mul_nonneg n1 n2) hr]
    have a4 : (2+4*r)/(1+4*r)/2 + r/5 ≤ 1/(1+r) := by
      rw [div_div, div_add_div _ _ (by nlinarith) (by norm_num), div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith [mul_nonneg hr hr, mul_nonneg hr (by linarith : 0 ≤ 1/4 - r), mul_nonneg (mul_nonneg hr hr) (by linarith : 0 ≤ 1/4 - r)]
    linarith [v1 (by linarith)]
  · have hu' : |u| < 1/4 := by
      by_contra hc
      have b1 := hu (not_lt.1 hc)
      have b2 : y^(2/3:ℝ) * r^2 ≤ 16 := by
        have e : y^(2/3:ℝ) * r^2 = (y*r^3)^(2/3:ℝ) := by
          rw [Real.mul_rpow hy (by positivity), ← Real.rpow_natCast r 3, ← Real.rpow_mul hr, ← Real.rpow_natCast r 2]; norm_num
        rw [e]
        refine (Real.rpow_le_rpow (by positivity) b1 (by norm_num)).trans_eq ?_
        rw [show (64:ℝ) = (4:ℝ)^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have b3 : 320/(1+r) ≤ y^(2/3:ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)] at h; rw [div_le_iff₀ (by linarith)]; linarith
      have b4 : 320/(1+r) * r^2 ≤ 16 := (mul_le_mul_of_nonneg_right b3 (by positivity)).trans b2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at b4
      nlinarith
    obtain ⟨u1, u2⟩ := abs_lt.1 hu'
    have c1 : 1/(1+2*(1+u)*r) ≤ 1/(1+3/2*r) := by gcongr; nlinarith
    have c2 : 1/(1+2*(1-u)*r) ≤ 1/(1+3/2*r) := by gcongr; nlinarith
    have c3 : 1/(1+r) - 1/(1+3/2*r) = r/2/((1+r)*(1+3/2*r)) := by field_simp; ring
    rcases le_total r 1 with hr1 | hr1
    · have : r/10 ≤ r/2/((1+r)*(1+3/2*r)) := by
        rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [mul_nonneg hr hr]
      linarith [v1 hr1]
    · have : 1/r^2/10 ≤ r/2/((1+r)*(1+3/2*r)) := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) hr, mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hr) hr]
      have h0 : 0 ≤ 1/r^2 := by positivity
      linarith [v2 hr1]

end NoLog
