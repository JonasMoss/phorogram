module

public import WeakTrend.Thirds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The endpoint intensity of the excursions of a Brownian bridge

`inten s t` = 1/(2π√(s(t-s)(1-t))(t-s)). Its integral over 0 < u < s, t < v < 1 is
2·arcsin(√(s(1-t)/(t(1-s))))/π (`inten_box`), the probability that the bridge has no zero in [s,t]. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- The endpoint intensity. -/
def inten (s t : ℝ) : ℝ := 1/(2*Real.pi*√(s*(t-s)*(1-t))*(t-s))

theorem inten_nonneg {s t : ℝ} (h : s ≤ t) : 0 ≤ inten s t := by
  have := sub_nonneg.mpr h
  have := Real.pi_pos
  unfold inten; positivity

theorem inten_meas : Measurable fun p : ℝ × ℝ => inten p.1 p.2 := by unfold inten; fun_prop

theorem inten_right {u t : ℝ} (h0 : 0 < u) (h1 : u < t) (h2 : t < 1) :
    ∫⁻ v in Ioo t 1, ENNReal.ofReal (inten u v) =
      ENNReal.ofReal (√(1-t)/(Real.pi*(1-u)*√u*√(t-u))) := by
  have hpi := Real.pi_pos
  have hu : 0 < √u := Real.sqrt_pos.mpr h0
  have hu1 : 0 < 1-u := by linarith
  have key := lint_deriv (F := fun v => -(√(1-v)/(Real.pi*(1-u)*√u*√(v-u)))) (f := inten u) h2 ?_
    (fun v hv => ?_) (fun v hv => inten_nonneg (by linarith [hv.1]))
  · rw [key]; congr 1; simp
  · refine ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_)
    have : 0 < √(v-u) := Real.sqrt_pos.mpr (by linarith [hv.1])
    positivity
  · have a1 : 0 < 1-v := by linarith [hv.2]
    have a2 : 0 < v-u := by linarith [hv.1]
    have s1 := Real.sqrt_pos.mpr a1
    have s2 := Real.sqrt_pos.mpr a2
    have d1 := ((hasDerivAt_id' v).const_sub 1).sqrt a1.ne'
    have d2 := (((hasDerivAt_id' v).sub_const u).sqrt a2.ne').const_mul (Real.pi*(1-u)*√u)
    refine (d1.div d2 (by positivity)).neg.congr_deriv ?_
    have e1 := Real.sq_sqrt a1.le
    have e2 := Real.sq_sqrt a2.le
    have e3 := Real.sq_sqrt h0.le
    rw [inten, Real.sqrt_mul (by positivity), Real.sqrt_mul h0.le]
    set A := √(1-v)
    set B := √(v-u)
    set C := √u
    have e4 : 1-u = A^2+B^2 := by rw [e1, e2]; ring
    rw [e4, ← e2]
    field_simp
    ring

theorem inten_box {s t : ℝ} (h0 : 0 < s) (h1 : s < t) (h2 : t < 1) :
    ∫⁻ u in Ioo 0 s, ∫⁻ v in Ioo t 1, ENNReal.ofReal (inten u v) =
      ENNReal.ofReal (2*Real.arcsin √(s*(1-t)/(t*(1-s)))/Real.pi) := by
  have hpi := Real.pi_pos
  have ht : 0 < t := h0.trans h1
  rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu =>
    inten_right hu.1 (hu.2.trans h1) h2]
  have key := lint_deriv (F := fun u => 2*Real.arcsin √(u*(1-t)/(t*(1-u)))/Real.pi)
    (f := fun u => √(1-t)/(Real.pi*(1-u)*√u*√(t-u))) h0 ?_ (fun u hu => ?_) (fun u hu => ?_)
  · rw [key]; congr 1; simp
  · refine (ContinuousOn.const_mul (Real.continuous_arcsin.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun u hu => ?_))) 2).div_const _
    have : 0 < 1-u := by linarith [hu.2]
    positivity
  · have a1 : 0 < 1-u := by linarith [hu.2]
    have a2 : 0 < t-u := by linarith [hu.2]
    have a3 : 0 < 1-t := by linarith
    have hu0 := hu.1
    set r := u*(1-t)/(t*(1-u)) with hr
    have r0 : 0 < r := by positivity
    have r1 : 1 - r = (t-u)/(t*(1-u)) := by rw [hr]; field_simp; ring
    have hr1 : 0 < 1 - r := by rw [r1]; positivity
    have d1 : HasDerivAt (fun u => u*(1-t)/(t*(1-u))) ((1-t)/(t*(1-u)^2)) u := by
      have := ((hasDerivAt_id' u).mul_const (1-t)).div
        (((hasDerivAt_id' u).const_sub 1).const_mul t) (by positivity)
      refine this.congr_deriv ?_
      field_simp; ring
    have d2 := d1.sqrt r0.ne'
    have s0 := Real.sqrt_pos.mpr r0
    have d3 := (Real.hasDerivAt_arcsin (x := √r) (by linarith) (by
      intro h; have := Real.sq_sqrt r0.le; rw [h] at this; linarith)).comp u d2
    refine ((d3.const_mul 2).div_const Real.pi).congr_deriv ?_
    rw [Real.sq_sqrt r0.le, r1, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul hu0.le]
    have s1 := Real.sqrt_pos.mpr hu0
    have s2 := Real.sqrt_pos.mpr a3
    have s3 := Real.sqrt_pos.mpr a2
    have s4 := Real.sqrt_pos.mpr (mul_pos ht a1)
    have e1 := Real.sq_sqrt a3.le
    have e2 := Real.sq_sqrt (mul_pos ht a1).le
    set P := √(t*(1-u))
    set A := √(1-t)
    have e3 : (1-t)/(t*(1-u)^2) = A^2/(P^2*(1-u)) := by rw [e1, e2]; field_simp
    rw [e3]
    field_simp
  · have a1 : 0 < 1-u := by linarith [hu.2]
    positivity

end OracleCount.WeakTrend
