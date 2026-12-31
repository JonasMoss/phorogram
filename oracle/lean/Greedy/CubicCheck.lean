import Greedy.CubicShares

/-! # An example and the axiom audit for the cubic error of the shares -/

open MeasureTheory Set GreedyShares
noncomputable section

/-- The density e^x/(e-1) on [0,1]. -/
def expDens (x : ℝ) : ℝ := Real.exp x/(Real.exp 1 - 1)

theorem exp_pos' : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]

theorem expDens_smooth : ContDiff ℝ 4 expDens := Real.contDiff_exp.div_const _

example : (∀ x, 0 ≤ expDens x) ∧ ∫ x in (0:ℝ)..1, expDens x = 1 := by
  refine ⟨fun x => div_nonneg (Real.exp_pos x).le exp_pos'.le, ?_⟩
  simp only [expDens]
  rw [intervalIntegral.integral_div, integral_exp, Real.exp_zero, div_self exp_pos'.ne']

/-- The theorem holds for this density and all bins in [0,1], and every bin has a best cut. -/
example : (∃ C : ℝ, ∀ a c u, 0 ≤ a → a < c → c ≤ 1 → BestCut expDens a c u →
      |share (derivWithin expDens (Icc 0 1)) a u c - 1/2| ≤ C*(c-a)^3) ∧
    ∀ a c : ℝ, a < c → ∃ u, BestCut expDens a c u := by
  refine ⟨cubic_shares expDens_smooth.contDiffOn fun x hx => ?_, fun a c h =>
    exists_bestCut h expDens_smooth.continuous.continuousOn⟩
  have h : HasDerivAt expDens (Real.exp x/(Real.exp 1 - 1)) x := (Real.hasDerivAt_exp x).div_const _
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact (div_pos (Real.exp_pos x) exp_pos').ne'

#check @cubic_shares
#print axioms cubic_shares
