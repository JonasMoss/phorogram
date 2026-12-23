module

public import CountClt.LimitDefs
import Mathlib.Tactic

/-! # A density with the same local unit of mass everywhere

For f(x) = 1/((2-x) log 2) on [0,1] the derivative is a multiple of f² (`flat_density`). So windows
of equal probability have equal length in local units. Outside [0,1] the function is extended
such that it is continuous. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- The density 1/((2-x) log 2) on [0,1]. -/
def flatDens (x : ℝ) : ℝ := 1/((1+|1-x|)*Real.log 2)

theorem flatDens_eq {x : ℝ} (hx : x ≤ 1) : flatDens x = 1/((2-x)*Real.log 2) := by
  rw [flatDens, abs_of_nonneg (by linarith)]; ring_nf

theorem flatDens_cont : Continuous flatDens := by
  have := Real.log_pos one_lt_two
  exact continuous_const.div (by fun_prop) fun x => by positivity

theorem flatDens_prim {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ z in (0:ℝ)..x, Real.log 2 * flatDens z ^ 2 = flatDens x - flatDens 0 := by
  have hl := Real.log_pos one_lt_two
  have h1 : ∫ z in (0:ℝ)..x, Real.log 2 * flatDens z ^ 2 =
      ∫ z in (0:ℝ)..x, 1/((2-z)^2*Real.log 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hx.1] at hz
    have : 0 < 2-z := by linarith [hz.2, hx.2]
    simp only [flatDens_eq (hz.2.trans hx.2)]
    field_simp
  have hd (z) (hz : z ∈ uIcc 0 x) :
      HasDerivAt (fun z => 1/((2-z)*Real.log 2)) (1/((2-z)^2*Real.log 2)) z := by
    rw [uIcc_of_le hx.1] at hz
    have h0 : 0 < 2-z := by linarith [hz.2, hx.2]
    have h2 := (((hasDerivAt_id z).const_sub 2).mul_const (Real.log 2)).inv
      (show (2 - id z)*Real.log 2 ≠ 0 by simp only [id]; positivity)
    simp only [id] at h2
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · field_simp
    · simp [one_div]
  have hc : ContinuousOn (fun z : ℝ => 1/((2-z)^2*Real.log 2)) (uIcc 0 x) := by
    refine continuousOn_const.div (by fun_prop) fun z hz => ?_
    rw [uIcc_of_le hx.1] at hz
    have h0 : 0 < 2-z := by linarith [hz.2, hx.2]
    positivity
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    flatDens_eq hx.2, flatDens_eq zero_le_one]

theorem flatDens_sloped : Sloped flatDens where
  pos x _ := by have := Real.log_pos one_lt_two; unfold flatDens; positivity
  slope := by
    have hl := Real.log_two_gt_d9
    have hl' := Real.log_two_lt_d9
    refine ⟨4, by norm_num, .inl fun x y hx hxy hy => ?_⟩
    have a1 : 0 < 2-x := by linarith
    have a2 : 0 < 2-y := by linarith
    have e : flatDens y - flatDens x = (y-x)*(1/((2-x)*(2-y)*Real.log 2)) := by
      rw [flatDens_eq hy, flatDens_eq (hxy.trans hy)]
      have : Real.log 2 ≠ 0 := by linarith
      field_simp; ring
    have b1 : 1 ≤ (2-x)*(2-y) := by nlinarith
    have b2 : (2-x)*(2-y) ≤ 4 := by nlinarith
    rw [e, div_eq_mul_one_div, mul_comm 4]
    refine ⟨mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (by linarith), mul_le_mul_of_nonneg_left ?_ (by linarith)⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  mass := by
    have hl := Real.log_pos one_lt_two
    have h1 : ∫ z in (0:ℝ)..1, flatDens z = ∫ z in (0:ℝ)..1, 1/((2-z)*Real.log 2) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le zero_le_one] at hz; exact flatDens_eq hz.2
    have hd (z) (hz : z ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun z => -Real.log (2-z)/Real.log 2) (1/((2-z)*Real.log 2)) z := by
      rw [uIcc_of_le zero_le_one] at hz
      have h0 : 0 < 2-z := by linarith [hz.2]
      have h2 := ((((hasDerivAt_id z).const_sub 2).log
        (show 2 - id z ≠ 0 from h0.ne')).neg).div_const (Real.log 2)
      simp only [id] at h2
      refine h2.congr_deriv ?_
      field_simp
    have hc : ContinuousOn (fun z : ℝ => 1/((2-z)*Real.log 2)) (uIcc 0 1) := by
      refine continuousOn_const.div (by fun_prop) fun z hz => ?_
      rw [uIcc_of_le zero_le_one] at hz
      have h0 : 0 < 2-z := by linarith [hz.2]
      positivity
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num

/-- **A density for which windows of equal probability have equal length in local units.** -/
theorem flat_density : ∃ f g, Smooth f g ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ Icc (0:ℝ) 1, g x = c*f x^2 :=
  ⟨flatDens, fun x => Real.log 2 * flatDens x ^ 2,
    ⟨flatDens_cont, flatDens_sloped, by have := flatDens_cont; fun_prop,
      fun x hx => by rw [flatDens_prim hx]; ring⟩,
    Real.log 2, Real.log_pos one_lt_two, fun _ _ => rfl⟩

end OracleCount.CLT
