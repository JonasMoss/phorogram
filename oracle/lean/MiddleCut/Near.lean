import SharpRisk.Basic
import RandomCuts.Cart
import HaarRisk.CartCut

/-! # A density near a line

On a short block f is close to a line with slope s. Then the bias of a bin is at least nearly that of the
line, and the contrast of a cut is close to that of the line. -/

open MeasureTheory Set
noncomputable section
namespace MiddleCut
open OracleCount

open OracleCount.RandomCuts (dev arch)
open OracleCount.Cart (scale)

variable {f : ℝ → ℝ} {l r v s e : ℝ}

/-- f is within e of the line v + s (x - l) on [l,r]. -/
def Line (f : ℝ → ℝ) (l r v s e : ℝ) : Prop := ∀ x ∈ Icc l r, |f x - (v + s*(x-l))| ≤ e

theorem line_var (l v s m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    s^2*(b-a)^3/12 ≤ ∫ x in a..b, (v + s*(x-l) - m)^2 := by
  have h (x : ℝ) : HasDerivAt (fun x => (v-m-s*l)^2*x + (v-m-s*l)*s*x^2 + s^2*x^3/3) ((v + s*(x-l) - m)^2) x := by
    have h1 := (((hasDerivAt_id x).const_mul ((v-m-s*l)^2)).add
      ((hasDerivAt_pow 2 x).const_mul ((v-m-s*l)*s))).add (((hasDerivAt_pow 3 x).const_mul (s^2)).div_const 3)
    exact h1.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have key : (b-a)*(v-m-s*l + s*(a+b)/2)^2 ≥ 0 := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
  nlinarith

/-- The bias is at least nearly that of the line. -/
theorem bias_ge (hf : Continuous f) (hL : Line f l r v s e) {a b η : ℝ} (ha : l ≤ a) (hab : a ≤ b)
    (hb : b ≤ r) (hη : 0 < η) : (1-η)*(s^2*(b-a)^3/12) - e^2/η*(b-a) ≤ SharpRisk.bias f a b := by
  rcases le_or_gt 1 η with h1 | h1
  · have h2 : 0 ≤ SharpRisk.bias f a b := intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
    have h3 : 0 ≤ s^2*(b-a)^3/12 := by have := sub_nonneg.mpr hab; positivity
    have h4 : 0 ≤ e^2/η*(b-a) := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
    nlinarith
  unfold SharpRisk.bias
  set m := (prim f b - prim f a)/(b-a)
  have i1 : IntervalIntegrable (fun x => (1-η)*(v + s*(x-l) - m)^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => e^2/η) volume a b := intervalIntegrable_const
  have i3 : IntervalIntegrable (fun x => (f x - m)^2) volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_mono_on hab (i1.sub i2) i3 fun x hx => by
    have h1 := hL x ⟨ha.trans hx.1, hx.2.trans hb⟩
    set u := v + s*(x-l) - m
    set y := f x - (v + s*(x-l)) with hy
    have e1 : f x - m = u + y := by simp only [u, hy]; ring
    have h2 : y^2 ≤ e^2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : y^2/η ≤ e^2/η := by gcongr
    have h4 : 0 ≤ (η*u + y)^2/η := by positivity
    have h5 : (η*u + y)^2/η = η*u^2 + 2*u*y + y^2/η := by field_simp; ring
    rw [e1]
    nlinarith [sq_nonneg y]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left (line_var l v s m hab) (show 0 ≤ 1-η by linarith)
  linarith

/-- The contrast is close to that of the line. -/
theorem dev_near (hf : Continuous f) (hL : Line f l r v s e) (hlr : l < r) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    |dev (prim f) l r (l+(r-l)*p) + s*(r-l)^2*(p*(1-p))/2| ≤ 2*e*(r-l)*p := by
  have hw := sub_pos.mpr hlr
  set u := l+(r-l)*p with hu
  have u1 : l ≤ u := by have := mul_nonneg hw.le hp.1; linarith
  have u2 : u ≤ r := by have := mul_le_of_le_one_right hw.le hp.2; linarith
  have part {b : ℝ} (hb : l ≤ b) (hbr : b ≤ r) : |prim f b - prim f l - (v*(b-l) + s*(b-l)^2/2)| ≤ e*(b-l) := by
    have h1 : prim f b - prim f l = ∫ x in l..b, f x := by
      unfold prim
      exact intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    have h2 : ∫ x in l..b, (v + s*(x-l)) = v*(b-l) + s*(b-l)^2/2 := by
      have h (x : ℝ) : HasDerivAt (fun x => v*(x-l) + s*(x-l)^2/2) (v + s*(x-l)) x := by
        have h1 : HasDerivAt (fun x => x - l) 1 x := (hasDerivAt_id x).sub_const l
        exact ((h1.const_mul v).add (((h1.pow 2).const_mul s).div_const 2)).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [h1, ← h2, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := b) (C := e)
      (f := fun x => f x - (v + s*(x-l))) fun x hx => by
        rw [uIoc_of_le hb] at hx
        exact hL x ⟨hx.1.le, hx.2.trans hbr⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)] at this
  have h1 := part u1 u2
  have h2 := part hlr.le le_rfl
  have e1 : dev (prim f) l r u + s*(r-l)^2*(p*(1-p))/2 =
      (prim f u - prim f l - (v*(u-l) + s*(u-l)^2/2)) - p*(prim f r - prim f l - (v*(r-l) + s*(r-l)^2/2)) := by
    unfold dev
    rw [show u - l = (r-l)*p by rw [hu]; ring]
    field_simp; ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hp.1]
  have h3 := mul_le_mul_of_nonneg_left h2 hp.1
  rw [show u - l = (r-l)*p by rw [hu]; ring] at h1
  rw [show u - l = (r-l)*p by rw [hu]; ring]
  linarith

end MiddleCut
