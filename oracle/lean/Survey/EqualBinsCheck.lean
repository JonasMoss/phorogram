import Survey.EqualBins
import RegularSecond.AIC.Example

/-! The hypotheses of `Survey.EqualBins` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/EqualBinsCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

private theorem line_deriv (x : ℝ) : deriv line x = 1 := by unfold line; simp

private theorem line_modulus : SlopeModulus line := ⟨0, fun t _ => by simp [line_deriv]⟩

private theorem low : ∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ line x := fun x hx => by unfold line; linarith [hx.1]

example : Costs line aic (klLoss line) (1/2) :=
  aic_cost line_density line_notUniform one_half_pos low line_modulus

/-- For ½ + x the share is √13/7, about 0.515. -/
example : Costs line crossVal (squareLoss line) (√13/7) := by
  have h := cross_cost line_density line_notUniform line_modulus
  have h1 : ∫ x in (0:ℝ)..1, line x = 1 := line_density.mass
  have h2 : ∫ x in (0:ℝ)..1, line x^2 = 13/12 := by
    have e (x : ℝ) : line x^2 = 1/4 + x + x^2 := by unfold line; ring
    simp only [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
    norm_num
  simp only [line_deriv, one_pow, mul_one, h1, h2, intervalIntegral.integral_const, sub_zero, one_smul, one_mul] at h
  have e : 1 / √(1 + 3*(1/(13/12))) = √13/7 := by
    rw [show (1:ℝ) + 3*(1/(13/12)) = 7^2/13 by norm_num, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num),
      one_div_div]
  rwa [e] at h

private theorem cut_line : cut line = OracleCount.RegularSecond.AIC.LogScore.ramp := rfl

/-- There is a measurable choice that minimizes AIC, and the loss at it is measurable. -/
example : ∃ K : ∀ n, Sample n → ℕ,
    (∀ᶠ n in atTop, ∀ᵐ X ∂samples line n, 0 < K n X ∧ ∀ m, 0 < m → aic n (K n X) X ≤ aic n m X) ∧
    ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => klLoss line n (K n X) X) (samples line n) := by
  obtain ⟨p, hp, hw, -⟩ := OracleCount.RegularSecond.AIC.ramp_aic
  have h : ∀ᶠ n in atTop, ∀ᵐ X ∂samples line n, 0 < p n X ∧ ∀ m, 0 < m → aic n (p n X) X ≤ aic n m X := by
    filter_upwards [hw] with n h1
    rw [← cut_line, ← samples_cut] at h1
    filter_upwards [h1, off_ae line_density line_notUniform n] with X h2 h3
    refine ⟨h2.1, fun m hm => ?_⟩
    rw [aic_eq h2.1 h3, aic_eq hm h3]
    exact h2.2 m hm
  refine ⟨p, h, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h1 hn
  refine (OracleCount.RegularSecond.AIC.LogScore.selected_kl (cut line) (hp n)).aestronglyMeasurable.congr ?_
  filter_upwards [h1, off_ae line_density line_notUniform n] with X h2 h3
  exact (kl_eq line_density one_half_pos low h2.1 hn h3).symm

/-- The same for cross-validation. -/
example : ∃ K : ∀ n, Sample n → ℕ,
    (∀ᶠ n in atTop, ∀ᵐ X ∂samples line n, 0 < K n X ∧ ∀ m, 0 < m → crossVal n (K n X) X ≤ crossVal n m X) ∧
    ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => squareLoss line n (K n X) X) (samples line n) := by
  have hU := cut_unit line_density line_notUniform
  obtain ⟨p, hp, hw⟩ := OracleCount.RegularSecond.AIC.first_winner
    (S := @OracleCount.RegularSecond.AIC.lscv) hU (.inl fun _ _ => rfl)
  have hw := hw.mono fun n h => h.mono fun X hX => hX.1
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [hw, eventually_gt_atTop 1] with n h1 hn
    rw [← samples_cut] at h1
    filter_upwards [h1, off_ae line_density line_notUniform n] with X h2 h3
    refine ⟨h2.1, fun m hm => ?_⟩
    rw [cross_eq h2.1 hn h3, cross_eq hm hn h3]
    exact h2.2 m hm
  · filter_upwards [hw] with n h1
    have h4 := OracleCount.RegularSecond.AIC.selected_measurable hU (hp n) h1
    rw [← samples_cut] at h1 h4
    refine h4.congr ?_
    filter_upwards [h1, off_ae line_density line_notUniform n] with X h2 h3
    exact (square_eq h2.1 h3).symm

#print axioms aic_cost
#print axioms cross_cost
