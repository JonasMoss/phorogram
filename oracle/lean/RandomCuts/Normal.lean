import RandomCuts.Midpoint

/-! # Bounds for the normal law, for the midpoint rule

Rational bounds for the two numbers in the recursion of the midpoint rule. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
variable {t x s₁ s₂ e₁ e₂ y a b : ℝ}

/-- The product 1·3·5⋯(2j+1). -/
def odds : ℕ → ℝ
  | 0 => 1
  | j+1 => odds j * (2*j+3)

theorem odds_pos : ∀ j, 0 < odds j
  | 0 => one_pos
  | j+1 => mul_pos (odds_pos j) (by positivity)

/-- The first N terms of the series 1 + x/3 + x²/15 + ⋯. -/
def series : ℕ → ℝ → ℝ
  | 0, _ => 0
  | N+1, x => series N x + x^N/odds N

theorem series_nonneg (hx : 0 ≤ x) : ∀ N, 0 ≤ series N x
  | 0 => le_rfl
  | N+1 => add_nonneg (series_nonneg hx N) (div_nonneg (by positivity) (odds_pos N).le)

theorem series_deriv (N : ℕ) (z : ℝ) : HasDerivAt (fun z => Real.exp (-(z^2/2)) * (z*series (N+1) (z^2)))
    (Real.exp (-(z^2/2)) * (1 - z^(2*N+2)/odds N)) z := by
  have he : HasDerivAt (fun z => Real.exp (-(z^2/2))) (Real.exp (-(z^2/2)) * (-z)) z := by
    refine ((hasDerivAt_pow 2 z).div_const 2).neg.exp.congr_deriv ?_
    norm_num
  induction N with
  | zero =>
    have h := he.mul (hasDerivAt_id z)
    simp only [series, odds, pow_zero, zero_add, div_one, mul_one] at h ⊢
    refine h.congr_deriv ?_
    simp only [id]; ring
  | succ N ih =>
    have hp := he.mul ((hasDerivAt_pow (2*N+3) z).div_const (odds (N+1)))
    have h := ih.add hp
    have e : (fun z => Real.exp (-(z^2/2)) * (z*series (N+1+1) (z^2))) = (fun z => Real.exp (-(z^2/2)) *
        (z*series (N+1) (z^2))) + fun z => Real.exp (-(z^2/2)) * (z^(2*N+3)/odds (N+1)) := by
      ext z
      simp only [Pi.add_apply]
      rw [series]; ring
    rw [e]
    refine h.congr_deriv ?_
    have h1 := (odds_pos N).ne'
    have h2 : (2*(N:ℝ)+3) ≠ 0 := by positivity
    rw [odds]
    push_cast
    field_simp
    ring

/-- The series for the normal integral, with a bound for the error. -/
theorem normal_series (ht : 0 ≤ t) (N : ℕ) :
    Real.exp (-(t^2/2)) * (t*series (N+1) (t^2)) ≤ ∫ z in (0:ℝ)..t, Real.exp (-(z^2/2)) ∧
    ∫ z in (0:ℝ)..t, Real.exp (-(z^2/2)) ≤ Real.exp (-(t^2/2)) * (t*series (N+1) (t^2)) +
      t*(t^2)^(N+1)/odds (N+1) := by
  have o := odds_pos N
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun z _ => series_deriv N z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [zero_mul, mul_zero, sub_zero] at h
  have i1 : IntervalIntegrable (fun z : ℝ => Real.exp (-(z^2/2))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun z : ℝ => Real.exp (-(z^2/2)) * (1 - z^(2*N+2)/odds N)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun z : ℝ => z^(2*N+2)/odds N) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← h]
  constructor
  · refine intervalIntegral.integral_mono_on ht i2 i1 fun z hz => ?_
    have h1 : 0 ≤ z^(2*N+2)/odds N := div_nonneg (pow_nonneg hz.1 _) o.le
    nlinarith [Real.exp_pos (-(z^2/2))]
  · have h2 : ∫ z in (0:ℝ)..t, z^(2*N+2)/odds N = t*(t^2)^(N+1)/odds (N+1) := by
      rw [intervalIntegral.integral_div, integral_pow, odds]
      push_cast
      have : (2*(N:ℝ)+3) ≠ 0 := by positivity
      rw [show (2*(N:ℝ)+2+1) = 2*N+3 by ring]
      field_simp
      ring
    rw [← h2, ← intervalIntegral.integral_add i2 i3]
    refine intervalIntegral.integral_mono_on ht i1 (i2.add i3) fun z hz => ?_
    have h1 : 0 ≤ z^(2*N+2)/odds N := div_nonneg (pow_nonneg hz.1 _) o.le
    have h3 : Real.exp (-(z^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg z; linarith)
    nlinarith

theorem exp_box (h0 : 0 ≤ y) (h1 : y ≤ 1) (ha : 0 ≤ a) (h2 : a + y^5/100 ≤ 1 - y + y^2/2 - y^3/6 + y^4/24)
    (h3 : 1 - y + y^2/2 - y^3/6 + y^4/24 + y^5/100 ≤ b) :
    a^64 ≤ Real.exp (-(64*y)) ∧ Real.exp (-(64*y)) ≤ b^64 := by
  have h := abs_le.mp (exp_poly h0 h1)
  have e : Real.exp (-(64*y)) = Real.exp (-y)^64 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  exact ⟨pow_le_pow_left₀ ha (by linarith [h.1]) _, pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [h.2]) _⟩

/-- Bounds for the two numbers in the recursion. -/
theorem prob_box (hx : 0 ≤ x) (N : ℕ) (hs0 : 0 ≤ s₁) (hs1 : s₁^2 ≤ x) (hs2 : x ≤ s₂^2) (hs : 0 ≤ s₂) (he0 : 0 ≤ e₁)
    (he1 : e₁ ≤ Real.exp (-(x/2))) (he2 : Real.exp (-(x/2)) ≤ e₂) :
    2*s₁*e₁/2.506629*series (N+1) x ≤ prob √x ∧
    prob √x ≤ 2*s₂/2.506628*(e₂*series (N+1) x + x^(N+1)/odds (N+1)) ∧
    2*√x*dens √x ≤ 2*s₂*e₂/2.506628 := by
  have r1 : s₁ ≤ √x := Real.le_sqrt_of_sq_le hs1
  have r2 : √x ≤ s₂ := (Real.sqrt_le_left hs).mpr hs2
  have r0 := Real.sqrt_nonneg x
  have hq := root_pi
  have hS := series_nonneg hx (N+1)
  have o := odds_pos (N+1)
  have he := Real.exp_pos (-(x/2))
  obtain ⟨n1, n2⟩ := normal_series r0 N
  rw [Real.sq_sqrt hx] at n1 n2
  have q0 : 0 < √(2*Real.pi) := by linarith
  have q1 : 1/2.506629 ≤ (√(2*Real.pi))⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le q0 hq.2.le
  have q2 : (√(2*Real.pi))⁻¹ ≤ 1/2.506628 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hq.1.le
  rw [prob, mass_eq r0]
  refine ⟨?_, ?_, ?_⟩
  · calc _ = 2*(1/2.506629)*(e₁*(s₁*series (N+1) x)) := by ring
      _ ≤ 2*(√(2*Real.pi))⁻¹*(Real.exp (-(x/2))*(√x*series (N+1) x)) := by gcongr
      _ ≤ _ := by gcongr
  · calc _ ≤ 2*(√(2*Real.pi))⁻¹*(Real.exp (-(x/2))*(√x*series (N+1) x) + √x*x^(N+1)/odds (N+1)) := by gcongr
      _ = 2*(√(2*Real.pi))⁻¹*√x*(Real.exp (-(x/2))*series (N+1) x + x^(N+1)/odds (N+1)) := by ring
      _ ≤ 2*(1/2.506628)*s₂*(e₂*series (N+1) x + x^(N+1)/odds (N+1)) := by gcongr
      _ = _ := by ring
  · rw [dens_eq, Real.sq_sqrt hx]
    calc _ = 2*√x*((√(2*Real.pi))⁻¹*Real.exp (-(x/2))) := rfl
      _ ≤ 2*s₂*(1/2.506628*e₂) := by gcongr
      _ = _ := by ring

theorem dens_low (hx : 0 ≤ x) (hs1 : s₁^2 ≤ x) (he0 : 0 ≤ e₁) (he1 : e₁ ≤ Real.exp (-(x/2))) :
    2*s₁*e₁/2.506629 ≤ 2*√x*dens √x := by
  have r1 : s₁ ≤ √x := Real.le_sqrt_of_sq_le hs1
  have hq := root_pi
  have q0 : 0 < √(2*Real.pi) := by linarith
  have q1 : 1/2.506629 ≤ (√(2*Real.pi))⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le q0 hq.2.le
  rw [dens_eq, Real.sq_sqrt hx]
  calc _ = 2*s₁*(1/2.506629*e₁) := by ring
    _ ≤ _ := by gcongr

theorem mid_root (l : ℝ) (hl : 0 < l) (hx : l^3/16 = x) : midCost l - 1 =
    4*x/3 + prob √x*(1 + 2*(midCost (l/2) - 1) - 4*x/3) - 2*√x*dens √x := by
  have h0 : 0 ≤ x := by rw [← hx]; positivity
  have h := mid_step hl (Real.sqrt_nonneg x) (by rw [Real.sq_sqrt h0, hx])
  rw [show l^3/12 = 4*x/3 by rw [← hx]; ring] at h
  linarith

theorem between {p p₁ p₂ A c r : ℝ} (h1 : p₁ ≤ p) (h2 : p ≤ p₂) (h3 : r ≤ A + p₁*c) (h4 : r ≤ A + p₂*c) :
    r ≤ A + p*c := by
  rcases le_total 0 c with h | h
  · exact h3.trans (by gcongr)
  · have := mul_le_mul_of_nonpos_right h2 h; linarith

/-- One step down for a lower bound. -/
theorem step_low (l : ℝ) (hl : 0 < l) (hx : l^3/16 = x) (N : ℕ) {r r' : ℝ} (hr : r' ≤ midCost (l/2) - 1)
    (hs0 : 0 ≤ s₁) (hs1 : s₁^2 ≤ x) (hs2 : x ≤ s₂^2) (hs : 0 ≤ s₂) (he0 : 0 ≤ e₁)
    (he1 : e₁ ≤ Real.exp (-(x/2))) (he2 : Real.exp (-(x/2)) ≤ e₂)
    (h1 : r ≤ 4*x/3 - 2*s₂*e₂/2.506628 + 2*s₁*e₁/2.506629*series (N+1) x*(1+2*r'-4*x/3))
    (h2 : r ≤ 4*x/3 - 2*s₂*e₂/2.506628 +
      2*s₂/2.506628*(e₂*series (N+1) x + x^(N+1)/odds (N+1))*(1+2*r'-4*x/3)) :
    r ≤ midCost l - 1 := by
  have h0 : 0 ≤ x := by rw [← hx]; positivity
  obtain ⟨p1, p2, p3⟩ := prob_box h0 N hs0 hs1 hs2 hs he0 he1 he2
  have p0 : 0 ≤ prob √x := measureReal_nonneg
  have h := between p1 p2 h1 h2
  rw [mid_root l hl hx]
  have := mul_le_mul_of_nonneg_left (show 1+2*r'-4*x/3 ≤ 1 + 2*(midCost (l/2) - 1) - 4*x/3 by linarith) p0
  linarith

/-- One step down for an upper bound. -/
theorem step_up (l : ℝ) (hl : 0 < l) (hx : l^3/16 = x) (N : ℕ) {r r' : ℝ} (hr : midCost (l/2) - 1 ≤ r')
    (hs0 : 0 ≤ s₁) (hs1 : s₁^2 ≤ x) (hs2 : x ≤ s₂^2) (hs : 0 ≤ s₂) (he0 : 0 ≤ e₁)
    (he1 : e₁ ≤ Real.exp (-(x/2))) (he2 : Real.exp (-(x/2)) ≤ e₂)
    (h1 : 4*x/3 - 2*s₁*e₁/2.506629 + 2*s₁*e₁/2.506629*series (N+1) x*(1+2*r'-4*x/3) ≤ r)
    (h2 : 4*x/3 - 2*s₁*e₁/2.506629 +
      2*s₂/2.506628*(e₂*series (N+1) x + x^(N+1)/odds (N+1))*(1+2*r'-4*x/3) ≤ r) :
    midCost l - 1 ≤ r := by
  have h0 : 0 ≤ x := by rw [← hx]; positivity
  obtain ⟨p1, p2, -⟩ := prob_box h0 N hs0 hs1 hs2 hs he0 he1 he2
  have p3 := dens_low h0 hs1 he0 he1
  have p0 : 0 ≤ prob √x := measureReal_nonneg
  have h := between (A := -(4*x/3 - 2*s₁*e₁/2.506629)) (c := -(1+2*r'-4*x/3)) (r := -r) p1 p2 (by linarith) (by linarith)
  rw [mid_root l hl hx]
  have := mul_le_mul_of_nonneg_left (show 1 + 2*(midCost (l/2) - 1) - 4*x/3 ≤ 1+2*r'-4*x/3 by linarith) p0
  linarith

end OracleCount.RandomCuts
