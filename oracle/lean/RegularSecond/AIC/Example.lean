module
public import RegularSecond.AIC.LogSelector
public import RegularSecond.AIC.Selector
public import RegularSecond.AIC.LogLine

/-! # Both second-order costs for the density 1/2+x
See oracle/survey.md, "Equal bins, AIC and hindsight". The statements are written out, so that they
can be read without the general definitions `logCost` and `squareCost`. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

open LogScore

/-- Squared error: the general theorem applies to the density 1/2+x. -/
theorem ramp_squared : squareCost ramp (fun _ => 1) (@lscv) ∧
    squareCost ramp (fun _ => 1) (fun {n} => @exactScore n ramp) :=
  squared_costs ramp_density

theorem ramp_on {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : ramp x = 1/2+x := Set.indicator_of_mem h _

/-- Its squared-error constant is √13/7. -/
theorem ramp_constant : 1/deviation ramp (fun _ => 1) = √13/7 :=
  line_cost ramp _ (fun _ h => ramp_on h) fun _ _ => rfl

/-- Likelihood: some measurable rule takes the least minimizer of classical AIC over all positive
counts, and its expected loss exceeds the best fixed count by half the expected hindsight gain. -/
theorem ramp_aic : ∃ p : ∀ n, (Fin n → ℝ) → ℕ, (∀ n, Measurable (p n)) ∧
    (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw ramp n, 0 < p n X ∧
      ∀ k : ℕ, 0 < k → classical (p n X) X ≤ classical k X) ∧
    Tendsto (fun n => ((∫ X, kl ramp (p n X) X ∂sampleLaw ramp n) - logRisk ramp n) /
      logGain ramp n) atTop (𝓝 (1/2)) := by
  obtain ⟨p,hp,hw⟩ := likelihood_winner ramp_density.toUnitH1 one_half_pos ramp_low none
  have w : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw ramp n, Wins (@classical) X (p n X) := by
    filter_upwards [hw] with n h
    filter_upwards [h] with X hX
    simpa [Wins,score,observed] using hX.1
  exact ⟨p,hp,w,(ramp_cost.1 p w (.of_forall fun n =>
    (selected_kl ramp (hp n)).aestronglyMeasurable)).2.1⟩

/-- Squared error: the same for leave-one-out cross-validation, with constant √13/7. -/
theorem ramp_lscv : ∃ p : ∀ n, (Fin n → ℝ) → ℕ, (∀ n, Measurable (p n)) ∧
    (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw ramp n, 0 < p n X ∧
      ∀ k : ℕ, 0 < k → lscv (p n X) X ≤ lscv k X) ∧
    Tendsto (fun n => ((∫ X, lossAt ramp (p n X) X ∂sampleLaw ramp n) - unitRisk ramp n) /
      unitGain ramp n) atTop (𝓝 (√13/7)) := by
  obtain ⟨p,hp,hw⟩ := first_winner (S := @lscv) ramp_density.toUnitH1 (.inl fun _ _ => rfl)
  have w : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw ramp n, Wins (@lscv) X (p n X) :=
    hw.mono fun n h => h.mono fun X hX => hX.1
  have t := (ramp_squared.1 p w (w.mono fun n h =>
    selected_measurable ramp_density.toUnitH1 (hp n) h)).2.1
  rw [ramp_constant] at t
  exact ⟨p,hp,w,t⟩

/-- The constant J of the likelihood gain, the integral of f'^2/f, is log 3. -/
theorem ramp_fisher : fisher ramp (fun _ => 1) = log 3 := line_hypotheses.2.2

end OracleCount.RegularSecond.AIC
