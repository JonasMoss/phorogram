import Penalised
import Mathlib.Tactic

/-! Axiom audit and concrete tests of the exported statements. -/
open MeasureTheory Filter Set OracleCount OracleCount.Penalised
open scoped Topology

#print axioms ProbabilityTheory.two_sided_dkw_general
#print axioms dkw
#print axioms sampleMass_sub_le_discrepancy
#print axioms dkw_intervals
#print axioms discrepancy_second
#print axioms exists_fine
#print axioms child_gain
#print axioms fit_comparison
#print axioms exists_countable_competitors
#print axioms exists_fit
#print axioms estimator_spec
#print axioms Coded.loss_measurable
#print axioms noise_bound
#print axioms pathwise_bound
#print axioms h1_mise_bound
#print axioms h1_expected_rate
#print axioms estimator_rate
#print axioms RiskBounds.tail
#print axioms factor_pos
#print axioms h1_mise_order
#print axioms estimator_order
#check @estimator_order

#check @h1_mise_bound
#check @h1_expected_rate
#check @h1_mise_order
#print lsScore
#print NearMax
#print RiskBounds

/-- The compactly supported law f(x)=2x has no positive floor on [0,1]. -/
private theorem ramp_h1 : H1Density (fun x => 2*x) := by
  have hd : deriv (fun x : ℝ => 2*x) = (fun _ => 2) := by
    funext x
    simp
  refine ⟨?_,?_,fun x h => mul_nonneg (by norm_num) h.1,?_⟩
  · have hl : LipschitzWith 2 (fun x : ℝ => 2*x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simp [Real.dist_eq, ← mul_sub, abs_mul]
    exact hl.lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [hd]
    exact intervalIntegrable_const
  · rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num

private theorem natural_width :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (1/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_one_div_cancel (by positivity : (n:ℝ)^(1/3:ℝ) ≠ 0)).symm

/-- One actual choice of fit, with price 2 and tolerance 1. -/
example : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    RiskBounds (iidLaw (densLaw (fun x => 2*x)) n)
      (scaledLoss (fun x => 2*x) (estimator n (1/(n:ℝ)^(1/3:ℝ)) 2 1)
        ((n:ℝ)^(2/3:ℝ))) M M :=
  estimator_rate (w := fun n => 1/(n:ℝ)^(1/3:ℝ)) ramp_h1 zero_lt_one
    zero_le_two zero_lt_one natural_width

/-- A split exactly on an observation. -/
example : sampleMass (fun _ : Fin 1 => (1:ℝ)/2) 0 (1/2) = 0 ∧
    sampleMass (fun _ : Fin 1 => (1:ℝ)/2) (1/2) 1 = 1 := by
  norm_num [sampleMass]

/-- Test both bounds with a density vanishing at the left endpoint. -/
example : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
    let L := fun X => histLoss (fun x => 2*x) X (estimator n (1/(n:ℝ)^(1/3:ℝ)) 2 1 X)
    Integrable L (GeneralPilot.sampleLaw (fun x => 2*x) n) ∧
    (n:ℝ)^(2/3:ℝ) * (∫ X, L X ∂GeneralPilot.sampleLaw (fun x => 2*x) n) ∈ Icc m M := by
  have hne : Nonconstant (fun x => 2*x) :=
    ⟨0,by simp,1,by simp,by norm_num⟩
  exact estimator_order (w := fun n => 1/(n:ℝ)^(1/3:ℝ)) ramp_h1 hne
    zero_le_two zero_lt_one zero_lt_one natural_width
