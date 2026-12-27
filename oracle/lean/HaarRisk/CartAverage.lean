module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Integrating the first-passage bound for the middle half. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open Real MeasureTheory ProbabilityTheory Set

def centerLaw := gaussianReal 0 (1/2)

instance : IsProbabilityMeasure centerLaw := by unfold centerLaw; infer_instance

theorem average (x : ℝ) :
    (∫ a, exp (-(x-a)^2) ∂centerLaw) = exp (-x^2/2)/√2 := by
  unfold centerLaw
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have he (a : ℝ) : gaussianPDFReal 0 (1/2) a • exp (-(x-a)^2) =
      ((√π)⁻¹ * exp (-x^2/2)) * exp (-2*(a-x/2)^2) := by
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero]
    norm_num
    rw [mul_assoc _ (exp _) _, ← exp_add, mul_assoc (√π)⁻¹ _ _, ← exp_add,
        show -a^2 + -(x-a)^2 = -x^2/2 + -(2*(a-x/2)^2) by ring]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun a : ℝ => exp (-2*a^2)),
    integral_gaussian, sqrt_div pi_pos.le]
  have := sqrt_pos.2 pi_pos
  field_simp

/-- A lower bound on the mean from crossing the levels √(u+1/6). -/
theorem numeric :
    1.006 < ∫ u in Ioc (0:ℝ) 3, exp (-(u+1/6)/2)/√2 := by
  let F := fun u : ℝ => -2 * exp (-(u+1/6)/2) / √2
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3)]
  have h (x : ℝ) : HasDerivAt F (exp (-(x+1/6)/2)/√2) x := by
    unfold F
    convert ((((((hasDerivAt_id' x).add_const (1/6)).neg).div_const 2).exp).const_mul
      (-2)).div_const (√2) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous fun x : ℝ => exp (-(x+1/6)/2)/√2).intervalIntegrable _ _)]
  have he : 4.48 ≤ exp (3/2) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1 : 11/12 ≤ exp (-(1/12)) := by linarith [add_one_le_exp (-(1/12))]
  have h2 : exp (-(3/2)) ≤ 1/4.48 := by rw [exp_neg, ← one_div]; gcongr
  have h3 : √2 ≤ 1.4143 := (sqrt_le_iff).2 (by norm_num)
  have h4 := mul_le_mul h1 (sub_le_sub_left h2 1) (by norm_num) (exp_pos _).le
  unfold F
  rw [show -((3:ℝ)+1/6)/2 = -(1/12) + -(3/2) by ring,
      show -((0:ℝ)+1/6)/2 = -(1/12) by ring, exp_add, ← sub_div,
      lt_div_iff₀ (by positivity : (0:ℝ) < √2)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional bound is uniform in the difference of the endpoints. -/
theorem layer {R : ℝ × Ω → ℝ} (hm : Measurable R) (hb : ∀ v, R v ∈ Icc 0 3)
    (ht : ∀ u ∈ Ioc (0:ℝ) 3, ∀ a : ℝ,
      exp (-(√(u+1/6)-a)^2) ≤ P.real {ω | u ≤ R (a,ω)}) :
    1.006 < ∫ v, R v ∂centerLaw.prod P := by
  have hi : Integrable R (centerLaw.prod P) :=
    (integrable_const (3:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hb v).1]; exact (hb v).2)
  rw [hi.integral_eq_integral_Ioc_meas_le (.of_forall fun v => (hb v).1)
    (.of_forall fun v => (hb v).2)]
  refine numeric.trans_le (integral_mono_of_nonneg (.of_forall fun _ => by positivity) ?_ ?_)
  · have hmono : Antitone (fun t => (centerLaw.prod P).real {v | t ≤ R v}) :=
      fun _ _ h => measureReal_mono (fun _ hv => le_trans h hv)
    exact (integrable_const (1:ℝ)).mono' hmono.measurable.aestronglyMeasurable
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
                              exact (measureReal_mono (subset_univ _)).trans (by simp))
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 3))] with u hu
  have hs : MeasurableSet {v | u ≤ R v} := measurableSet_le measurable_const hm
  have ii := (integrable_const (μ := centerLaw.prod P) (1:ℝ)).indicator hs
  rw [← sq_sqrt (show 0 ≤ u+1/6 by linarith [hu.1]), ← average,
    ← integral_indicator_one hs]
  change _ ≤ ∫ x, {v | u ≤ R v}.indicator (fun _ => (1:ℝ)) x ∂centerLaw.prod P
  rw [integral_prod _ ii]
  refine integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) ii.integral_prod_left ?_
  refine .of_forall fun a => ?_
  have hs' := hs.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk a))
  change MeasurableSet {ω | u ≤ R (a,ω)} at hs'
  have ha := ht u hu a
  rw [← integral_indicator_one hs'] at ha
  exact ha

end OracleCount.Cart
