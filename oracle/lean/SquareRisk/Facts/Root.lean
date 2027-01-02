module

public import SquareRisk.Facts.Cut

/-! # The slope of f from the slope of f²

Section 3 of the note. `slope_root`: where f > 0 and f² has the slope d, f has the slope d/(2f).
`slope_zero`: a function g ≥ 0 has no slope but 0 at a zero. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f g : ℝ → ℝ} {x d r : ℝ}

/-- The inequality at one point. Here a = f y, b = f x, t = y - x. -/
theorem root_point {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r) (ht : |t| ≤ r) :
    (a - b - d/(2*b)*t)^2 ≤ (5 + 2*(2*|d| *r/b^2)^2)/(2*b^2) * (a^2 - b^2 - d*t)^2 +
      (2*|d| *r/b^2)^2*d^2*r^2/b^2 := by
  set e := 2*|d| *r/b^2
  have he : 0 ≤ e := by positivity
  have heb : e*b^2 = 2*|d| *r := by simp only [e]; field_simp
  set u := a - b
  set q := a^2 - b^2 - d*t
  have hw : a^2 - b^2 = u*(u + 2*b) := by simp only [u]; ring
  have hwa : |a^2 - b^2| = |u| * (a + b) := by
    rw [show a^2 - b^2 = u*(a+b) by simp only [u]; ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a+b)]
  have hu : |u| ≤ a + b := abs_le.mpr ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  have hdt : |d*t| ≤ |d| *r := by rw [abs_mul]; gcongr
  have hu2 : u^2 ≤ |a^2 - b^2| := by
    rw [hwa, ← sq_abs, pow_two]; gcongr
  have hu1 : |u| * b ≤ |a^2 - b^2| := by rw [hwa]; gcongr; linarith
  have h4 : u^4 ≤ 4*q^2 + e^2*(a^2-b^2)^2 := by
    rcases le_total |u| (e*b) with h | h
    · have h1 : u^2 ≤ (e*b)^2 := by rw [← sq_abs]; gcongr
      have h2 : (|u| *b)^2 ≤ (a^2-b^2)^2 := by rw [← sq_abs (a^2-b^2)]; gcongr
      rw [mul_pow, sq_abs] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg e)
      have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
      nlinarith [sq_nonneg q]
    · have h1 : 2*(|d| *r) ≤ |a^2-b^2| := by nlinarith
      have h2 : |a^2-b^2| ≤ 2*|q| := by
        have := abs_sub_abs_le_abs_sub (a^2-b^2) (d*t)
        linarith
      have h3 : (u^2)^2 ≤ (2*|q|)^2 := by gcongr; linarith
      rw [mul_pow, sq_abs] at h3
      nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (a^2-b^2))]
  have h5 : (a^2-b^2)^2 ≤ 2*q^2 + 2*(d^2*r^2) := by
    have h6 : (d*t)^2 ≤ (|d| *r)^2 := by rw [← sq_abs (d*t)]; gcongr
    rw [mul_pow, mul_pow, sq_abs] at h6
    nlinarith [sq_nonneg (q - d*t), show a^2 - b^2 = q + d*t by simp only [q]; ring]
  have h6 : u - d/(2*b)*t = (q - u^2)/(2*b) := by
    rw [show q - u^2 = 2*b*u - d*t by simp only [q, hw]; ring]; field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg e)
  rw [h6, div_pow, show (5 + 2*e^2)/(2*b^2)*q^2 + e^2*d^2*r^2/b^2 =
    (2*((5+2*e^2)*q^2 + 2*(e^2*d^2*r^2)))/(2*b)^2 by field_simp]
  gcongr
  nlinarith [sq_nonneg (q + u^2)]

/-- **Where f > 0, the slope of f² gives the slope of f.** -/
theorem slope_root (h : Nice f) (hx : 0 < f x) (hs : SlopeAt (sq f) x d) :
    SlopeAt f x (d/(2*f x)) := by
  set b := f x
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun r : ℝ => (2*|d| *r/b^2)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h0.const_mul (2*|d|)).div_const (b^2)).pow 2
  have h1 : Tendsto (fun r : ℝ => (5 + 2*(2*|d| *r/b^2)^2)/(2*b^2) *
      ((∫ y in (x-r)..(x+r), (sq f y - sq f x - d * (y-x)) ^ 2) / r ^ 3) +
      2*((2*|d| *r/b^2)^2*d^2/b^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((he.const_mul 2).const_add 5).div_const (2*b^2)).mul hs).add
      (((he.mul_const (d^2)).div_const (b^2)).const_mul 2)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
      (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have i1 : IntervalIntegrable (fun y => (f y - f x - d/(2*b)*(y-x))^2) volume (x-r) (x+r) := by
      simpa only [sub_sub] using
        sub_sq_ii h.one (v := fun y => f x + d/(2*b)*(y-x)) (by fun_prop) (x-r) (x+r)
    have i2 : IntervalIntegrable (fun y => (sq f y - sq f x - d*(y-x))^2) volume (x-r) (x+r) := by
      simpa only [sub_sub] using
        sub_sq_ii h.two (v := fun y => sq f x + d*(y-x)) (by fun_prop) (x-r) (x+r)
    have h2 := intervalIntegral.integral_mono_on (by linarith) i1
      ((i2.const_mul ((5 + 2*(2*|d| *r/b^2)^2)/(2*b^2))).add
        (intervalIntegrable_const (c := (2*|d| *r/b^2)^2*d^2*r^2/b^2))) fun y hy =>
      root_point (h.nonneg y) hx hr (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans_eq ?_
    field_simp
    ring

/-- **At a zero of g ≥ 0 the slope is 0.** -/
theorem slope_zero (h : Loc g) (h0 : ∀ y, 0 ≤ g y) (hx : g x = 0) (hs : SlopeAt g x d) : d = 0 := by
  have key : ∀ r, 0 < r → d^2/3 ≤ (∫ y in (x-r)..(x+r), (g y - g x - d*(y-x))^2)/r^3 := by
    intro r hr
    rw [le_div_iff₀ (by positivity), hx]
    have i1 (a b : ℝ) : IntervalIntegrable (fun y => (g y - 0 - d*(y-x))^2) volume a b := by
      simpa only [sub_sub] using sub_sq_ii h (v := fun y => 0 + d*(y-x)) (by fun_prop) a b
    have i2 (a b : ℝ) : IntervalIntegrable (fun y => d^2*(y-x)^2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have e (a b : ℝ) : ∫ y in a..b, d^2*(y-x)^2 = d^2*(((b-x)^3 - (a-x)^3)/3) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun y => y^2) x, integral_pow]
      norm_num
    have hn := ae_of_all (volume.restrict (Ioc (x-r) (x+r)))
      fun y => sq_nonneg (g y - 0 - d*(y-x))
    rcases le_total 0 d with hd | hd
    · have h1 := intervalIntegral.integral_mono_on (by linarith : x-r ≤ x) (i2 _ _) (i1 _ _)
        fun y hy => by
          have := mul_nonneg (h0 y) (mul_nonneg hd (sub_nonneg.mpr hy.2))
          nlinarith [sq_nonneg (g y)]
      have h2 := intervalIntegral.integral_mono_interval (μ := volume) le_rfl
        (by linarith : x-r ≤ x) (by linarith : x ≤ x+r) hn (i1 _ _)
      rw [e] at h1
      refine le_trans (le_of_eq ?_) (h1.trans h2); ring
    · have h1 := intervalIntegral.integral_mono_on (by linarith : x ≤ x+r) (i2 _ _) (i1 _ _)
        fun y hy => by
          have := mul_nonneg (h0 y) (mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr hy.1))
          nlinarith [sq_nonneg (g y)]
      have h2 := intervalIntegral.integral_mono_interval (μ := volume) (by linarith : x-r ≤ x)
        (by linarith : x ≤ x+r) le_rfl hn (i1 _ _)
      rw [e] at h1
      refine le_trans (le_of_eq ?_) (h1.trans h2); ring
  have h1 := ge_of_tendsto hs (by filter_upwards [self_mem_nhdsWithin] with r hr using key r hr)
  have : d^2 = 0 := le_antisymm (by linarith) (sq_nonneg d)
  simpa using this

end OracleCount.SquareRisk.Facts
