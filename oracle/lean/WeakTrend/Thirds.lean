module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The density 1/(2π√(s x (1-s-x)))

This is the law of three positive numbers s, x, 1-s-x with sum 1 (a Dirichlet law with parameters
1/2). In the limit it is the law of the gap (s, s+x) between two zeros that covers a uniform
random point. Here: the total mass is 1. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- The triangle s > 0, x > 0, s + x < 1. -/
def tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- The density on the triangle. -/
def thirds (p : ℝ × ℝ) : ℝ := tri.indicator (fun p => 1/(2*Real.pi*√(p.1*p.2*(1-p.1-p.2)))) p

theorem tri_meas : MeasurableSet tri := by
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem thirds_nonneg (p : ℝ × ℝ) : 0 ≤ thirds p :=
  indicator_nonneg (fun _ _ => by positivity) p

theorem thirds_meas : Measurable thirds := by
  refine Measurable.indicator ?_ tri_meas
  fun_prop

/-- A nonnegative derivative on an open interval. -/
theorem lint_deriv {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi : IntervalIntegrable f volume a b := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F) (by rwa [uIcc_of_le hab.le])
      ?_ ?_ <;> rw [min_eq_left hab.le, max_eq_right hab.le]
    · exact hd
    · exact h0
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF hd hi,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hi)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ h0))]

theorem arc_int {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal (1/√(x*(a-x))) = ENNReal.ofReal Real.pi := by
  have h := lint_deriv (F := fun x => Real.arcsin ((2*x-a)/a)) (f := fun x => 1/√(x*(a-x))) ha
    (by fun_prop) (fun x hx => ?_) fun x _ => by positivity
  · rw [h]
    congr 1
    rw [show (2*a-a)/a = 1 by field_simp; ring, show (2*0-a)/a = -1 by field_simp; ring,
      Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]
    ring
  · have h1 : (2*x-a)/a ≠ -1 := by
      rw [ne_eq, div_eq_iff ha.ne']; intro h; linarith [hx.1]
    have h2 : (2*x-a)/a ≠ 1 := by
      rw [ne_eq, div_eq_iff ha.ne']; intro h; linarith [hx.2]
    have h3 := (Real.hasDerivAt_arcsin h1 h2).comp x
      ((((hasDerivAt_id' x).const_mul 2).sub_const a).div_const a)
    refine h3.congr_deriv ?_
    have h4 : 0 < x*(a-x) := mul_pos hx.1 (by linarith [hx.2])
    have h5 : 1 - ((2*x-a)/a)^2 = (2/a)^2*(x*(a-x)) := by field_simp; ring
    rw [h5, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have := Real.sqrt_pos.mpr h4
    field_simp

theorem root_int : ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (1/(2*√s)) = 1 := by
  have h := lint_deriv (F := Real.sqrt) (f := fun s => 1/(2*√s)) one_pos
    (Real.continuous_sqrt.continuousOn) (fun x hx => Real.hasDerivAt_sqrt hx.1.ne')
    fun x _ => by positivity
  rw [h]; simp

/-- **The total mass is one.** -/
theorem thirds_lint : ∫⁻ p, ENNReal.ofReal (thirds p) = 1 := by
  rw [Measure.volume_eq_prod, lintegral_prod _ thirds_meas.ennreal_ofReal.aemeasurable]
  rw [← root_int, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hs]
    have ha : 0 < 1-s := by linarith [hs.2]
    have hpi := Real.pi_pos
    have hs0 := Real.sqrt_pos.mpr hs.1
    have e (x : ℝ) : ENNReal.ofReal (thirds (s, x)) = (Ioo 0 (1-s)).indicator
        (fun x => ENNReal.ofReal (1/(2*Real.pi*√s)) * ENNReal.ofReal (1/√(x*((1-s)-x)))) x := by
      by_cases hx : x ∈ Ioo 0 (1-s)
      · rw [indicator_of_mem hx, thirds, indicator_of_mem (show (s,x) ∈ tri from
          ⟨hs.1, hx.1, by simp only; linarith [hx.2]⟩), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only
        rw [mul_assoc s, Real.sqrt_mul hs.1.le]
        ring
      · rw [indicator_of_notMem hx, thirds, indicator_of_notMem (fun h : (s,x) ∈ tri => hx
          ⟨h.2.1, by have := h.2.2; simp only at this; linarith⟩), ENNReal.ofReal_zero]
    simp only [e]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      arc_int ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · rw [indicator_of_notMem hs]
    have e (x : ℝ) : thirds (s, x) = 0 := indicator_of_notMem (fun h : (s,x) ∈ tri => hs
      ⟨h.1, by have := h.2.1; have := h.2.2; simp only at *; linarith⟩) _
    simp [e]

theorem thirds_integrable : Integrable thirds := by
  refine ⟨thirds_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ thirds_nonneg), thirds_lint]
  exact ENNReal.one_lt_top

theorem thirds_int : ∫ p, thirds p = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ thirds_nonneg)
    thirds_meas.aestronglyMeasurable, thirds_lint, ENNReal.toReal_one]

end OracleCount.WeakTrend
