import TautRange.Area
import TautRange.CertUp
import TautRange.CertLow
import TautRange.Main
import BrownianRange.Main
import Information.Positive
import TautString.Risk

/-! # The first digits of the constant of the taut string

* `psi_le`, `le_psi`: polynomials in exp(-x/2) above and below the chance ψ(x) that a Brownian
  motion reaches x + s².
* `mean_between`: 0.79 ≤ E max(W(t) - t²) ≤ 0.7911.
* `tautG_digits`: 0.6635 < G < 0.6645.
* `string_between`: for large n the taut string has more than 2.04 times the risk of the oracle and
  less than 0.81 times the risk of every partition fixed before the data, also one chosen with f
  known. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString SharpRisk Information GeneralPilot

/-- The scale of the coefficients. -/
abbrev dd : Int := 10^9

theorem up_chain : Good (2^100) (3/2) 1 upSt3 ∧ upSt3.length = 25 ∧
    ∀ c ∈ upData, c.length ≤ 25 → ∀ t ∈ Ico (0:ℝ) (3/2), (dd:ℝ) ≤ tsum c 1 t 1 := by
  have hw : (0:Int) < 16 := by norm_num
  have hD : (0:Int) < 2^100 := by norm_num
  obtain ⟨a1, a2, a3⟩ := run_sound hw hD up_run0 (by
    simp only [Int.cast_zero, zero_div]; exact good_start (2^100) 25 1)
  obtain ⟨b1, b2, b3⟩ := run_sound hw hD up_run1 (by convert a1 using 1; norm_num)
  obtain ⟨c1, c2, c3⟩ := run_sound hw hD up_run2 (by convert b1 using 1; norm_num)
  have l0 : upSt0.length = 25 := by simp [upSt0]
  rw [l0] at a2 a3; rw [a2] at b2 b3; rw [b2] at c2 c3
  norm_num at a3 b3 c1 c3
  refine ⟨c1, c2, fun c hc hl t ht => ?_⟩
  rcases lt_or_ge t (1/2) with h | h
  · have := a3 c hc hl t ht.1 h; norm_num at this ⊢; exact this
  rcases lt_or_ge t 1 with h' | h'
  · have := b3 c hc hl t h h'; norm_num at this ⊢; exact this
  · have := c3 c hc hl t h' ht.2; norm_num at this ⊢; exact this

theorem low_chain : Good (2^100) 2 1 lowSt6 ∧ lowSt6.length = 28 ∧
    ∀ c ∈ lowData, c.length ≤ 28 → ∀ t ∈ Ico (0:ℝ) 2, -(dd:ℝ) ≤ tsum c 1 t 1 := by
  have hw : (0:Int) < 24 := by norm_num
  have hD : (0:Int) < 2^100 := by norm_num
  obtain ⟨a1, a2, a3⟩ := run_sound hw hD low_run0 (by
    simp only [Int.cast_zero, zero_div]; exact good_start (2^100) 28 1)
  obtain ⟨b1, b2, b3⟩ := run_sound hw hD low_run1 (by convert a1 using 1; norm_num)
  obtain ⟨c1, c2, c3⟩ := run_sound hw hD low_run2 (by convert b1 using 1; norm_num)
  obtain ⟨d1, d2, d3⟩ := run_sound hw hD low_run3 (by convert c1 using 1; norm_num)
  obtain ⟨e1, e2, e3⟩ := run_sound hw hD low_run4 (by convert d1 using 1; norm_num)
  obtain ⟨f1, f2, f3⟩ := run_sound hw hD low_run5 (by convert e1 using 1; norm_num)
  have l0 : lowSt0.length = 28 := by simp [lowSt0]
  rw [l0] at a2 a3; rw [a2] at b2 b3; rw [b2] at c2 c3; rw [c2] at d2 d3; rw [d2] at e2 e3
  rw [e2] at f2 f3
  norm_num at a3 b3 c3 d3 e3 f1 f3
  refine ⟨f1, f2, fun c hc hl t ht => ?_⟩
  rcases lt_or_ge t (1/3) with h1 | h1
  · have := a3 c hc hl t ht.1 h1; norm_num at this ⊢; exact this
  rcases lt_or_ge t (2/3) with h2 | h2
  · have := b3 c hc hl t h1 h2; norm_num at this ⊢; exact this
  rcases lt_or_ge t 1 with h3 | h3
  · have := c3 c hc hl t h2 h3; norm_num at this ⊢; exact this
  rcases lt_or_ge t (4/3) with h4 | h4
  · have := d3 c hc hl t h3 h4; norm_num at this ⊢; exact this
  rcases lt_or_ge t (5/3) with h5 | h5
  · have := e3 c hc hl t h4 h5; norm_num at this ⊢; exact this
  · have := f3 c hc hl t h5 ht.2; norm_num at this ⊢; exact this

theorem up_len : ∀ c ∈ upData, c.length ≤ 25 := by decide
theorem low_len : ∀ c ∈ lowData, c.length ≤ 28 := by decide

/-- **The four upper bounds for ψ.** -/
theorem psi_le {c : List Int} (hc : c ∈ upData) (x : ℝ) (hx : 0 ≤ x) : dd * psi x ≤ bd c x := by
  obtain ⟨h1, h2, h3⟩ := up_chain
  have hl := up_len c hc
  have he (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (dd:ℝ) * q^11 ≤ tsum c 1 (3/2) q := by
    have := end_sound (by norm_num) (3/2) (10^9) 11 upSt3 c h1 (by rw [h2]; exact hl)
      (List.all_eq_true.1 up_end c hc) hq
    exact this
  refine hit_le (T := 3/2) (m := 11) hx (by norm_num) (by push_cast; norm_num) (fun t ht => ?_)
    fun q hq => by push_cast; push_cast at he; exact he q hq
  push_cast at ht
  rcases ht.2.lt_or_eq with h | h
  · exact h3 c hc hl t ⟨ht.1, h⟩
  · rw [h]; simpa using he 1 (by simp)

/-- **The two lower bounds for ψ.** -/
theorem le_psi {c : List Int} (hc : c ∈ lowData) (x : ℝ) (hx : 0 ≤ x) : -bd c x ≤ dd * psi x := by
  obtain ⟨h1, h2, h3⟩ := low_chain
  have hl := low_len c hc
  have he (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : 0 ≤ tsum c 1 2 q := by
    have := end_sound (by norm_num) 2 0 0 lowSt6 c h1 (by rw [h2]; exact hl)
      (List.all_eq_true.1 low_end c hc) hq
    simpa using this
  refine hit_ge (T := 2) hx (by norm_num) (fun t ht => ?_)
    fun q hq => by push_cast; exact he q hq
  push_cast at ht
  rcases ht.2.lt_or_eq with h | h
  · exact h3 c hc hl t ⟨ht.1, h⟩
  · rw [h]
    have := he 1 (by simp)
    have h4 : (0:ℝ) ≤ dd := by norm_num
    linarith

theorem split {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in Ioi a, phi x = (∫ x in a..b, phi x) + ∫ x in Ioi b, phi x := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi (phi_int.mono_set (Ioi_subset_Ioi ha)) hab
  linarith

theorem mean_ge : 79/100 ≤ ∫ p, M p ∂two := by
  have e1 : xq 1 = 0 := by simp [xq]
  have x1 := xq_le (a := 1) (b := 4/5) (by norm_num) (by norm_num)
  have x2 := xq_le (a := 4/5) (b := 1/5) (by norm_num) (by norm_num)
  rw [e1] at x1
  rw [mean_eq, split le_rfl x1, split x1 x2]
  have h3 : 0 ≤ ∫ x in Ioi (xq (1/5)), phi x := integral_nonneg phi_nonneg
  have h1 := win_ge (le_psi (c := low1) (by simp [lowData])) (by norm_num) (a := 1) (b := 4/5)
    (by norm_num) (by norm_num) le_rfl
  have h2 := win_ge (le_psi (c := low2) (by simp [lowData])) (by norm_num) (a := 4/5) (b := 1/5)
    (by norm_num) (by norm_num) (by norm_num)
  have h : ((10^18 * (79/100) : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 low_area
  push_cast [← areaR_cast] at h
  rw [e1] at h1
  push_cast at h1 h2
  linarith

theorem mean_le : ∫ p, M p ∂two ≤ 7911/10000 := by
  have x0 := xq_nonneg (a := 999/1000) (by norm_num) (by norm_num)
  have x1 := xq_le (a := 999/1000) (b := 21/25) (by norm_num) (by norm_num)
  have x2 := xq_le (a := 21/25) (b := 7/10) (by norm_num) (by norm_num)
  have x3 := xq_le (a := 7/10) (b := 1/2) (by norm_num) (by norm_num)
  rw [mean_eq, split le_rfl x0, split x0 x1, split (x0.trans x1) x2, split (x0.trans (x1.trans x2)) x3]
  have h0 : ∫ x in (0:ℝ)..xq (999/1000), phi x ≤ 2 * (1000/999 - 1) := by
    have h1 : ∫ x in (0:ℝ)..xq (999/1000), phi x ≤ ∫ x in (0:ℝ)..xq (999/1000), (1:ℝ) :=
      intervalIntegral.integral_mono_on x0 (phi_win le_rfl x0) intervalIntegrable_const
        fun x _ => phi_le_one x
    refine h1.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, xq]
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 999/1000 by norm_num)
    norm_num at this ⊢; linarith
  have hcap := up_cap
  simp only [Bool.and_eq_true] at hcap
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hcap
  have q1 := cap_sound (by norm_num) (by norm_num) p1
  have q2 := cap_sound (by norm_num) (by norm_num) p2
  have q3 := cap_sound (by norm_num) (by norm_num) p3
  have q4 := cap_sound (by norm_num) (by norm_num) p4
  have h1 := win_le (psi_le (c := up1) (by simp [upData])) (by norm_num) (a := 999/1000)
    (b := 21/25) (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_ofNat, Int.cast_one] using q1)
  have h2 := win_le (psi_le (c := up2) (by simp [upData])) (by norm_num) (a := 21/25)
    (b := 7/10) (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_ofNat, Int.cast_one] using q2)
  have h3 := win_le (psi_le (c := up3) (by simp [upData])) (by norm_num) (a := 7/10)
    (b := 1/2) (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_ofNat, Int.cast_one] using q3)
  have h4 := tail_le (psi_le (c := up4) (by simp [upData])) (by norm_num) (a := 1/2)
    (by norm_num) (by norm_num) (by simpa only [Int.cast_ofNat, Int.cast_one] using q4)
  have h : _ ≤ ((10^18 * (7911/10000) : ℚ) : ℝ) := Rat.cast_le.2 up_area
  push_cast [← areaR_cast] at h
  push_cast at h1 h2 h3 h4
  linarith

/-- **The mean of the maximum of W(t) - t² is between 0.79 and 0.7911.** -/
theorem mean_between : 0.79 ≤ ∫ p, M p ∂two ∧ ∫ p, M p ∂two ≤ 0.7911 :=
  ⟨by have := mean_ge; norm_num at *; exact this, by have := mean_le; norm_num at *; exact this⟩

/-- **The constant of the taut string is 0.664 to three digits.** -/
theorem tautG_digits : 0.6635 < tautG ∧ tautG < 0.6645 := by
  obtain ⟨h1, h2⟩ := mean_between
  have h3 : ((4:ℝ)^(2/3:ℝ))^3 = 16 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have h4 : (0:ℝ) < 4^(2/3:ℝ) := by positivity
  have h5 : (2.5198:ℝ) < 4^(2/3:ℝ) := lt_of_pow_lt_pow_left₀ 3 h4.le (by rw [h3]; norm_num)
  have h6 : (4:ℝ)^(2/3:ℝ) < 2.5199 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h3]; norm_num)
  rw [tautG_eq]
  constructor <;> norm_num at * <;> nlinarith

/-- **The string has more than 2.04 times the constant of the oracle, and less than 0.81 times that
of the best partition fixed before the data.** -/
theorem tautG_ratio : 2.04*sharpC < tautG ∧ tautG < 0.81*classicalK := by
  obtain ⟨h1, h2⟩ := tautG_digits
  have h3 := BrownianRange.sharpC_between.2
  have h4 : (0.8252:ℝ) < classicalK := by
    rw [classicalK_eq]
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  constructor <;> norm_num at * <;> linarith

/-- **The taut string against the two oracles.** One measurable rule H, the taut string histogram
of every sample without ties for large n, has for every density in H¹[0,1] that is piecewise
monotone and not uniform, and for large n, more than 2.04 times the risk of the best histogram for
the sample, and less than 0.81 times the risk of every partition fixed before the data. -/
theorem string_between {ε : ℕ → ℝ} (hε : Radius ε) : ∃ H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Function.Injective X → (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      ∃ B v, IsString X (ε n) B v ∧ tautHist X B v = H n X) ∧
    ∀ f, H1Density f → PiecewiseMonotone f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ᶠ n in atTop,
      2.04 * (∫ X, oracleLoss f X ∂sampleLaw f n) <
        ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n ∧
      ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n < 0.81 * fixedRisk f n := by
  obtain ⟨S, H, -, -, h, hr⟩ := taut_string_rule hε
  refine ⟨H, h.mono fun n h1 X h2 h3 => ?_, fun f hf hm hne => ?_⟩
  · obtain ⟨B, v, h4, -, h5⟩ := h1 X h2 h3
    exact ⟨B, v, h4, h5⟩
  have hJ := J_pos hf hne
  have h1 := (hr f hf hm).1
  have h2 := (oracle_tendsto hf).const_mul 2.04
  have h3 := (fixed_tendsto hf).const_mul 0.81
  have a1 : 2.04 * (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) <
      tautG * roughness f := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right tautG_ratio.1 hJ
  have a2 : tautG * roughness f <
      0.81 * (3 / (2 * (6:ℝ)^(1/3:ℝ)) * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right tautG_ratio.2 hJ
  filter_upwards [h2.eventually_lt h1 a1, h1.eventually_lt h3 a2, eventually_gt_atTop 0]
    with n b1 b2 hn
  have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hn'.le
    linarith
  · refine lt_of_mul_lt_mul_left ?_ hn'.le
    linarith

end OracleCount.TautRange
