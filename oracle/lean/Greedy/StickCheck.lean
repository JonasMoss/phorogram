import Greedy.Stick

/-! # An example and the axiom audit for one random candidate per bin -/

open MeasureTheory Set Filter GreedyCandidates OracleCount.GeneralPilot
open scoped Topology ENNReal

/-- The density 6x(1-x) has the critical point 1/2. -/
example : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
    ∫⁻ p, ENNReal.ofReal (finalLoss (fun x => 6*(x*(1-x))) p.1 p.2)
      ∂(sampleLaw (fun x => 6*(x*(1-x))) n).prod (candLaw 1)) atTop (𝓝 ∞) := by
  have d (x : ℝ) : HasDerivAt (fun x : ℝ => 6*(x*(1-x))) (6*(1-2*x)) x := by
    have := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).const_mul 6
    exact this.congr_deriv (by simp only [id]; ring)
  have e : deriv (fun x : ℝ => 6*(x*(1-x))) = fun x => 6*(1-2*x) := funext fun x => (d x).deriv
  have d2 : HasDerivAt (fun x : ℝ => 6*(1-2*x)) (-12) (1/2) := by
    have := (((hasDerivAt_id (1/2:ℝ)).const_mul 2).const_sub 1).const_mul 6
    exact this.congr_deriv (by norm_num)
  refine critical_point_sticks (Continuous.continuousOn (by fun_prop)) (fun x hx => ?_) ?_
    (z := 1/2) ⟨by norm_num, by norm_num⟩ (by rw [e]; norm_num) (by rw [e, d2.deriv]; norm_num)
  · have := sub_nonneg.mpr hx.2
    have := hx.1
    positivity
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 3*x^2-2*x^3) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · have := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
      exact this.congr_deriv (by norm_num; ring)

#check @one_candidate_sticks
#check @critical_point_sticks
#print axioms one_candidate_sticks
#print axioms critical_point_sticks
