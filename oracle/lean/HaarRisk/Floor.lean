module
public import HaarRisk.Transfer
public import HaarRisk.Local
public import Information.Achieve
import Mathlib.Tactic

/-! Integrate the pointwise estimate before removing the critical band. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk
open Information SharpRisk GeneralPilot
variable {f : ℝ → ℝ} {b η : ℝ}
local notation "I" => Ico (0:ℝ) 1

private def goal (f : ℝ → ℝ) (x : ℝ) := haarK * (ext f x * |deriv f x|)^(2/3:ℝ)
private def band (f : ℝ → ℝ) (η b x : ℝ) :=
  if |deriv f x| ≤ b then max 0
    (goal f x - ext f x/(η*b) - (deriv f x)^2*(1/b)^2/12 - 1/b) else 0

private theorem goal_pos (hf : H1Density f) (x : ℝ) : 0 ≤ goal f x := by
  have h : 0 ≤ ∫ z : ℝ, |z|^(4/3:ℝ) ∂gaussianReal 0 1 :=
    integral_nonneg fun _ => by positivity
  have := hf.dens.nonneg x
  unfold goal haarK classicalK
  positivity

private theorem band_bounds (hf : H1Density f) (hη : 0 < η) (hb : 0 < b) (x : ℝ) :
    0 ≤ band f η b x ∧ band f η b x ≤ goal f x := by
  have := hf.dens.nonneg x
  unfold band
  split
  · exact ⟨le_max_left _ _, max_le (goal_pos hf x)
      (((sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))).trans
        (sub_le_self _ (by positivity)))⟩
  · exact ⟨le_rfl,goal_pos hf x⟩

private theorem band_meas (hf : H1Density f) (η b : ℝ) : Measurable (band f η b) := by
  have := hf.dens.cont
  have := measurable_deriv f
  unfold band goal
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
  fun_prop

private theorem goal_int (hf : H1Density f) :
    IntegrableOn (goal f) I ∧ (∫ x in I, goal f x) = haarK * J f := by
  have hi := (riskDensity_integrable hf).const_mul haarK
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    ← integrableOn_congr_set_ae Ico_ae_eq_Ioc] at hi
  have eq : EqOn (goal f) (fun x => haarK * (f x * |deriv f x|)^(2/3:ℝ)) I := by
    intro x hx
    unfold goal
    rw [ext_eq (Ico_subset_Icc_self hx)]
  refine ⟨hi.congr_fun eq.symm measurableSet_Ico, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico eq, J, intervalIntegral.integral_of_le zero_le_one,
    integral_Ico_eq_integral_Ioc, integral_const_mul]

private theorem band_limit (hf : H1Density f) (hη : 0 < η) :
    Tendsto (fun k : ℕ => ∫ x in I, band f η (k+1) x) atTop (𝓝 (haarK * J f)) := by
  rw [← (goal_int hf).2]
  refine tendsto_integral_of_dominated_convergence (F := fun k : ℕ => band f η (k+1))
    (goal f) (fun k => (band_meas hf _ _).aestronglyMeasurable) (goal_int hf).1 ?_ ?_
  · intro k
    filter_upwards with x
    obtain ⟨hp,hu⟩ := band_bounds hf hη (show 0 < (k:ℝ)+1 by positivity) x
    exact (Real.norm_of_nonneg hp).trans_le hu
  · filter_upwards with x
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht
    have h2 := (tendsto_const_nhds (x := ext f x)).div_atTop (ht.const_mul_atTop hη)
    have H := (tendsto_const_nhds (x := (0:ℝ))).max ((((tendsto_const_nhds (x := goal f x)).sub
      h2).sub (((h1.pow 2).const_mul ((deriv f x)^2)).div_const 12)).sub h1)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      sub_zero, max_eq_right (goal_pos hf x)] at H
    refine H.congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop |deriv f x|)] with k hk
    simp only [band, hk, ite_true]

/-- A single band suffices uniformly over all fine trees and all large n. -/
public theorem haar_floor (hf : H1Density f) (hη : 0 < η) :
    FineFloor (ext f) η (haarK * J f) := by
  intro ε he
  obtain ⟨k,hk⟩ := ((band_limit hf hη).eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  let b : ℝ := k+1
  let a := 1/b
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by
    have : 1 ≤ b := by unfold b; simp
    exact (one_div_le_one_div_of_le zero_lt_one this).trans (by simpa)
  refine ⟨b,hb,?_⟩
  by_contra hh
  obtain ⟨N,hN,h⟩ := extraction_of_frequently_atTop ((not_eventually.mp hh).and_eventually
    (scale_top.eventually (eventually_gt_atTop (η*b))))
  have hm (j) : 0 < widthScale (N j) := (mul_pos hη hb).trans (h j).2
  have h' j := (h j).1
  push Not at h'
  choose T hv ht hbad using h'
  let U j := (T j).field (meanNode (ext f) (N j) (widthScale (N j)) a b (b^5))
    (widthScale (N j)) b 0 1
  have hs j := meanNode_nonneg hf.dens (N j) (widthScale (N j)) a b (pow_pos hb 5).le
  have hu j := field_mean hf.dens (N j) a b (hm j) (pow_pos hb 5).le (hv j)
  have un j x : 0 ≤ U j x := field_nonneg (hv j) (hs j) (hm j) x
  let F j x := min (band f η b x) (U j x)
  have lim : Tendsto (fun j => ∫ x in I, F j x) atTop (𝓝 (∫ x in I, band f η b x)) := by
    refine tendsto_integral_of_dominated_convergence (F := F) (goal f) ?_ (goal_int hf).1 ?_ ?_
    · exact fun j => ((band_meas hf η b).aemeasurable.min (hu j).1.aemeasurable).aestronglyMeasurable
    · intro j
      filter_upwards with x
      obtain ⟨hp,hl⟩ := band_bounds hf hη hb x
      exact (Real.norm_of_nonneg (le_min hp (un j x))).trans_le ((min_le_left _ _).trans hl)
    · filter_upwards [ae_restrict_mem measurableSet_Ico, ext_ae_deriv hf] with x hx hd
      apply tendsto_const_nhds.congr'
      by_cases hc : |deriv f x| ≤ b
      · have he' : 0 < a*(η*a) := by positivity
        filter_upwards [hN.tendsto_atTop.eventually
          (local_bound hf.dens hd hc hb ha hη he')] with j hj
        have hw : η*b ≤ widthScale (N j)*(1-0) := by simpa using (h j).2.le
        have hl := field_lower (hv j) (ht j) (hs j) (hm j) ha hab hη (hf.dens.nonneg x)
          he'.le le_rfl le_rfl hx hw hj
        rw [mul_div_cancel_right₀ _ (mul_pos hη ha).ne'] at hl
        exact (min_eq_left (show band f η b x ≤ U j x by
          simp only [band, hc, ite_true]; exact max_le (un j x) hl)).symm
      · filter_upwards with j
        exact (min_eq_left (show band f η b x ≤ U j x by simp only [band, hc, ite_false]; exact un j x)).symm
  obtain ⟨j,hj⟩ := (lim.eventually (lt_mem_nhds hk)).exists
  have hle : (∫ x in I, F j x) ≤ ∫ x in I, U j x := by
    have hb' : IntegrableOn (band f η b) I :=
      (goal_int hf).1.mono' (band_meas hf η b).aestronglyMeasurable (Eventually.of_forall fun x =>
        (Real.norm_of_nonneg (band_bounds hf hη hb x).1).trans_le (band_bounds hf hη hb x).2)
    exact integral_mono (hb'.inf (hu j).1) (hu j).1 (fun x => min_le_right _ _)
  have heq : (∫ x in I, U j x) = _ := (hu j).2
  rw [heq, ← integral_div] at hle
  exact (hbad j).not_ge (hj.le.trans hle)
end OracleCount.HaarRisk
