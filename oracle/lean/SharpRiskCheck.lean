import SharpRisk

/-! Audit of the sharp risk theorems. Run with `lake env lean oracle/lean/SharpRiskCheck.lean`. -/

open OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot MeasureTheory Set Filter
open scoped Topology

#print axioms modelRisk_near
#print axioms modelRisk_ge
#print axioms block_compare
#print axioms block_errors
#print axioms average_limit
#print axioms oracle_upper
#print axioms oracle_lower
#print axioms linear_lower
#print axioms sharpC_pos
#print axioms sharp_oracle_risk
#print axioms pilot_sharp_risk
#print axioms data_driven_sharp
#check @sharp_oracle_risk
#check @pilot_sharp_risk
#check @data_driven_sharp

/-- The definition of the loss is the integrated squared error of the histogram. -/
example (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2 := rfl

/-- The linear density: the limit is C ∫ (1/2+x)^{2/3}. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss density X ∂sampleLaw density n)
    atTop (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ))) := by
  have h := oracle_tendsto density_h1
  have hd : deriv density = fun _ => 1 :=
    funext fun x => ((hasDerivAt_id' x).const_add (1/2:ℝ)).deriv
  simpa [hd, density] using h

/-- The uniform density: the scaled risk tends to zero. -/
example (h : H1Density fun _ => 1) : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, oracleLoss (fun _ => 1) X ∂sampleLaw (fun _ => 1) n) atTop (𝓝 0) := by
  simpa using oracle_tendsto h
