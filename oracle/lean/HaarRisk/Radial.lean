module
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Integrating a capped quadratic against the radial density of a bivariate
standard Gaussian. The cap becomes active at radius √(2c/v). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive

theorem radial_capped {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (∫ r in Ioi (0:ℝ), r * Real.exp (-(r^2)/2) * min c (v*r^2/2)) =
      v*(1-Real.exp (-(c/v))) := by
  rcases hv.eq_or_lt with h|hv
  · subst v
    simp [min_eq_right hc]
  let R := Real.sqrt (2*c/v)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = 2*c/v := Real.sq_sqrt (by positivity)
  have hcap : v*R^2/2 = c := by rw [hR2]; field_simp
  let F := fun r : ℝ => r * Real.exp (-(r^2)/2) * min c (v*r^2/2)
  let G := fun r : ℝ => -v * (r^2/2+1) * Real.exp (-(r^2)/2)
  let H := fun r : ℝ => -c * Real.exp (-(r^2)/2)
  have hex (r : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-(x^2)/2))
      (Real.exp (-(r^2)/2) * (-r)) r := by
    apply HasDerivAt.exp
    convert (((hasDerivAt_id' r).pow 2).neg.div_const 2) using 1
    norm_num
    ring
  have hG : ∀ r ∈ uIcc (0:ℝ) R, HasDerivAt G (F r) r := by
    rw [uIcc_of_le hR]
    intro r hr
    have h : v*r^2/2 ≤ c := by
      rw [← hcap]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.1 hr.2 _) hv.le) (by norm_num)
    unfold G F
    rw [min_eq_right h]
    convert (((((hasDerivAt_id' r).pow 2).div_const 2).add_const 1).const_mul
      (-v)).fun_mul (hex r) using 1
    norm_num
    ring
  have hH : ∀ r ∈ Ici R, HasDerivAt H (F r) r := by
    intro r hr
    have h : c ≤ v*r^2/2 := by
      rw [← hcap]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR hr _) hv.le) (by norm_num)
    unfold H F
    rw [min_eq_left h]
    convert (hex r).const_mul (-c) using 1
    ring
  have pos : ∀ r ∈ Ioi R, 0 ≤ F r := by
    intro r hr
    have : 0 ≤ r := hR.trans (le_of_lt hr)
    unfold F
    positivity
  have lim : Tendsto H atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => -(r^2)/2) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa [H, Function.comp_def] using (Real.tendsto_exp_atBot.comp h).const_mul (-c)
  have hi : IntervalIntegrable F volume 0 R :=
    (show Continuous F by unfold F; fun_prop).intervalIntegrable _ _
  change (∫ r in Ioi (0:ℝ), F r) = _
  rw [← Ioc_union_Ioi_eq_Ioi hR,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.1
      (integrableOn_Ioi_deriv_of_nonneg' hH pos lim),
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi,
    integral_Ioi_of_hasDerivAt_of_nonneg' hH pos lim]
  unfold G H
  rw [show -(R^2)/2 = -(c/v) by rw [hR2]; ring]
  norm_num
  linear_combination -Real.exp (-(c/v)) * hcap

theorem radial (v : ℝ) (hv : 0 ≤ v) :
    (∫ r in Set.Ioi (0:ℝ), r * Real.exp (-(r^2)/2) * min (446631/400000) (v*r^2/2)) =
      v*(1-Real.exp (-((446631/400000)/v))) :=
  radial_capped (by norm_num) hv

end OracleCount.HaarRisk.Adaptive
