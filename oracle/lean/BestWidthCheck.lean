import BestWidth

/-! Checks for the least constant over widths and prices. Run with
`lake env lean oracle/lean/BestWidthCheck.lean`. -/
open OracleCount OracleCount.BestWidth OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory Filter

/-- The hypotheses of `bias_third` can be met: a best width and price exist, and so do exact fits. -/
example : ∃ δ p : ℝ, 0 < δ ∧ 0 ≤ p ∧ unitRisk δ p = bestUnitRisk ∧ ∃ l : ℕ → Path → List Bin,
    ∀ a < bestUnitRisk*δ/3, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤
      ∫⁻ W, ENNReal.ofReal (total (bias (δ^(3/2:ℝ))) (l n W)) ∂wiener := by
  obtain ⟨δ,p,h1,h2,h3⟩ := best_attained
  choose l hl he using fun n W => attained (δ^(3/2:ℝ)) p 0 n W
  exact ⟨δ,p,h1,h2,h3,l,fun a ha => bias_third h1 h2 h3 l
    (fun n => ae_of_all _ fun W => ⟨hl n W,(he n W).symm⟩) (by rw [h3]; linarith)⟩

#print axioms loss_continuous
#print axioms best_attained
#print axioms density_attained
#print axioms square_attained
#print axioms risk_identity
#print axioms risk_free
#print axioms bias_third
