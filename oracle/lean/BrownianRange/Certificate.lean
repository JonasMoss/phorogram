module

public import BrownianRange.Smooth
import Mathlib.Tactic

/-! # A lower bound for the cost of every partition of one path

Let p be the derivative of the exponential smoother of w. Convexity turns p into a lower bound for the
sum of the noise and b² times the squared distance from w to its polygon. The distance is paid for by a
function M of the path and by the cubes of the bin lengths. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open BrownianC AlmostSure

/-- The derivative of the smoother. -/
def slope (b T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := b/2 * (fwd b w t + bwd b T w t)

/-- The derivative of `slope`. -/
def curv (b T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := b^2/2 * (bwd b T w t - fwd b w t)

variable {w M c : ℝ → ℝ} {b T u v t : ℝ}

theorem slope_deriv (hw : Continuous w) (b T t : ℝ) :
    HasDerivAt (slope b T w) (curv b T w t) t := by
  have hp {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : HasDerivAt (fun t => ∫ r in a..t, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he (k : ℝ) : HasDerivAt (fun t => exp (k*t)) (exp (k*t)*k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have h1 : slope b T w = fun t => b/2 * (exp (b*t) * (exp (b*(-T)) * w T) -
      b * exp (b*t) * (∫ r in T..t, exp ((-b)*r) * w r) -
      b * exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r) := by
    funext t
    have e1 : ∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * w r =
        b * exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext r
      rw [show b*(r-t) = (-b)*t + b*r by ring, exp_add]; ring
    have e2 : ∫ r in t..T, b * exp (b*(t-r)) * w r =
        -(b * exp (b*t) * ∫ r in T..t, exp ((-b)*r) * w r) := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_const_mul]
      congr 2; funext r
      rw [show b*(t-r) = b*t + (-b)*r by ring, exp_add]; ring
    rw [slope, fwd, bwd, e1, e2, show b*(t-T) = b*t + b*(-T) by ring, exp_add]
    ring
  have h2 := (((he b).mul_const (exp (b*(-T)) * w T)).sub (((he b).const_mul b).mul
    (hp (f := fun r => exp ((-b)*r) * w r) (by fun_prop) T))).sub
      (((he (-b)).const_mul b).mul (hp (f := fun r => exp (b*r) * w r) (by fun_prop) 0))
  rw [h1]
  refine (h2.const_mul (b/2)).congr_deriv ?_
  have e1 : ∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * w r =
      b * exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext r
    rw [show b*(r-t) = (-b)*t + b*r by ring, exp_add]; ring
  have e2 : ∫ r in t..T, b * exp (b*(t-r)) * w r =
      -(b * exp (b*t) * ∫ r in T..t, exp ((-b)*r) * w r) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_const_mul]
    congr 2; funext r
    rw [show b*(t-r) = b*t + (-b)*r by ring, exp_add]; ring
  have e3 : exp (b*t) * exp ((-b)*t) = 1 := by rw [← exp_add]; simp
  rw [curv, fwd, bwd, e1, e2, show b*(t-T) = b*t + b*(-T) by ring, exp_add]
  linear_combination (-b^2 * w t) * e3

theorem slope_cont (hw : Continuous w) (b T : ℝ) : Continuous (slope b T w) :=
  continuous_iff_continuousAt.2 fun t => (slope_deriv hw b T t).continuousAt

theorem curv_eq (b T : ℝ) (w : ℝ → ℝ) (t : ℝ) : curv b T w t = b * (slope b T w t - b * fwd b w t) := by
  unfold curv slope; ring

theorem fwd_cont (hw : Continuous w) (b : ℝ) : Continuous (fwd b w) := by
  have h1 : fwd b w = fun t => w t - b * exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r := by
    funext t
    rw [fwd, ← intervalIntegral.integral_const_mul]
    congr 2; funext r
    rw [show b*(r-t) = (-b)*t + b*r by ring, exp_add]; ring
  rw [h1]
  have : Continuous fun t => ∫ r in (0:ℝ)..t, exp (b*r) * w r :=
    intervalIntegral.continuous_primitive
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) _
  fun_prop

theorem curv_cont (hw : Continuous w) (b T : ℝ) : Continuous (curv b T w) := by
  have h1 := slope_cont hw b T
  have h2 := fwd_cont hw b
  rw [show curv b T w = fun t => b * (slope b T w t - b * fwd b w t) from funext (curv_eq b T w)]
  fun_prop

/-- The value of the chord at t. -/
def chord (w : ℝ → ℝ) (u v t : ℝ) : ℝ := ((v-t) * w u + (t-u) * w v)/(v-u)

/-- What a path must pay at time t if M is granted. -/
def dual (b T : ℝ) (w M : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * curv b T w t * w t + slope b T w t^2 + curv b T w t^2/b^2 + M t

theorem dual_cont (hw : Continuous w) (hM : Continuous M) (b T : ℝ) : Continuous (dual b T w M) := by
  have h1 := slope_cont hw b T
  have h2 := curv_cont hw b T
  unfold dual; fun_prop

theorem bin_lower (hw : Continuous w) (hM : Continuous M) (hc : Continuous c) (hb : b ≠ 0)
    (huv : u < v) (h : ∀ t ∈ Icc u v, b^2 * (chord w u v t - w t)^2 ≤ M t + c t)
    (hcub : ∫ t in u..v, c t ≤ (v-u)^3/12) (T : ℝ) :
    2 * slope b T w v * w v - 2 * slope b T w u * w u - ∫ t in u..v, dual b T w M t ≤
      pinCost w (u,v) := by
  have hd : v - u ≠ 0 := (sub_pos.2 huv).ne'
  set m := (w v - w u)/(v-u) with hm
  have hl (t : ℝ) : chord w u v t = w u + m*(t-u) := by rw [chord, hm]; field_simp; ring
  have h1 := slope_cont hw b T
  have h2 := curv_cont hw b T
  have hdu := dual_cont hw hM b T
  have hF (t : ℝ) : HasDerivAt (fun t => 2 * slope b T w t * (w u + m*(t-u)))
      (2 * curv b T w t * (w u + m*(t-u)) + 2 * slope b T w t * m) t := by
    refine (((slope_deriv hw b T t).const_mul 2).mul
      ((((hasDerivAt_id t).sub_const u).const_mul m).const_add (w u))).congr_deriv ?_
    simp
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v) (fun t _ => hF t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e1 : w u + m*(v-u) = w v := by rw [hm]; field_simp; ring
  simp only [e1, sub_self, mul_zero, add_zero] at hG
  rw [← hG, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hdu.intervalIntegrable _ _)]
  have h3 : ∫ t in u..v, ((2 * curv b T w t * (w u + m*(t-u)) + 2 * slope b T w t * m) -
      dual b T w M t) ≤ ∫ t in u..v, (m^2 + c t) := by
    refine intervalIntegral.integral_mono_on huv.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have h4 := h t ht
    rw [hl] at h4
    unfold dual
    set p := slope b T w t
    set q := curv b T w t
    set l := w u + m*(t-u)
    have e : (q/b + b*(w t - l))^2 = q^2/b^2 + 2*q*(w t - l) + b^2*(l - w t)^2 := by
      field_simp; ring
    nlinarith [sq_nonneg (m - p), sq_nonneg (q/b + b*(w t - l))]
  refine h3.trans ?_
  rw [intervalIntegral.integral_add (by simp) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  have e2 : (v-u) * m^2 = (w v - w u)^2/(v-u) := by rw [hm]; field_simp
  rw [pinCost, e2]
  linarith

/-- The bound for the best partition. -/
theorem pin_lower (hw : Continuous w) (h0 : w 0 = 0) (hM : Continuous M) (hb : b ≠ 0) (hT : 0 ≤ T)
    (h : ∀ u v, 0 ≤ u → u < v → v ≤ T → ∃ c : ℝ → ℝ, Continuous c ∧
      (∀ t ∈ Icc u v, b^2 * (chord w u v t - w t)^2 ≤ M t + c t) ∧ ∫ t in u..v, c t ≤ (v-u)^3/12) :
    2 * slope b T w T * w T - ∫ t in (0:ℝ)..T, dual b T w M t ≤ pinOpt T w := by
  have := PseudoRegular.pathPart_nonempty hT
  refine le_ciInf fun B => ?_
  have hdu := dual_cont hw hM b T
  have ht := PseudoRegular.bin_telescope B.2 hT
    fun t => 2 * slope b T w t * w t - ∫ r in (0:ℝ)..t, dual b T w M r
  simp only [h0, mul_zero, intervalIntegral.integral_same, sub_zero] at ht
  rw [← ht]
  refine Finset.sum_le_sum fun e he => ?_
  have hp := B.2.proper e he
  obtain ⟨c, hc, h1, h2⟩ := h e.1 e.2 hp.1 hp.2.1 hp.2.2
  refine le_trans (le_of_eq ?_) (bin_lower hw hM hc hb hp.2.1 h1 h2 T)
  rw [← intervalIntegral.integral_interval_sub_left (hdu.intervalIntegrable 0 e.2)
    (hdu.intervalIntegrable 0 e.1)]
  ring

end OracleCount.BrownianRange
